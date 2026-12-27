import LeanEDA.InputInitializationSemantics
import LeanEDA.InitialInterfaceProofs

/-! Positional current-state layout for the actual production allocator.
The incoming state vector is explicit: state allocation neither invents a
zero initial state nor evaluates the next-state RHS. Initial-value metadata
is produced later by compileStates. -/
namespace LeanEDA.StateInitialization
open Backend Synth Elab DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs LoweringProofs ContextExtensionProofs DynamicLoweringProofs
open SourceSizing ContextualNormalizeProofs InputInitialization InputEvaluation
open InitializationMaps ResolverMetadata

def isStateNode : Node → Bool
  | .state .. => true
  | _ => false

def stateCount (nodes : Array Node) : Nat := nodes.toList.countP isStateNode

def stateNodes (name : String) (first count : Nat) : Array Node :=
  ((List.range' first count).map (Node.state name)).toArray

def addStateNodes (ctx : Context) (name : String) (first count : Nat) : Context :=
  {ctx with builder := {ctx.builder with circuit := {ctx.builder.circuit with
    nodes := ctx.builder.circuit.nodes ++ stateNodes name first count}}}

def publishState (ctx : Context) (name : String) (bits : Array Wire) : Context :=
  {ctx with values := ctx.values.insert name (Bus.ofArray bits)}

/-- Clocked declarations in original equation order. Missing declarations have
no structural layout; actual allocation separately rejects their lookup. -/
def stateSignals (declarations : Std.HashMap String Signal)
    (equations : List Equation) : List Signal :=
  equations.filterMap fun eq => if eq.clock.isSome then declarations[eq.name]? else none

def stateBitCount (signals : List Signal) : Nat :=
  (signals.map Signal.width).sum

def layoutStateSignals : List Signal → Context → Context
  | [], ctx => ctx
  | d :: rest, ctx =>
    layoutStateSignals rest (publishState (addStateNodes ctx d.name 0 d.width) d.name
      (wireRange ctx.builder.circuit.nodes.size d.width))

def layoutStates (equations : List Equation) (ctx : Context) : Context :=
  layoutStateSignals (stateSignals ctx.declarations equations) ctx

/-- Each signal denotes its incoming positional state slice. Repeated names
are permitted only if the supplied environment satisfies every occurrence. -/
def StatesAgree (states : Array Bool) (env : InputEnv) : List Signal → Nat → Prop
  | [], _ => True
  | d :: rest, offset =>
    env d.width d.name = inputSlice states offset d.width ∧
      StatesAgree states env rest (offset+d.width)

/-- Structural state buses, in the same equation/low-bit order as allocation. -/
def statePorts : List Signal → Nat → List Port
  | [], _ => []
  | d :: rest, start =>
    ⟨d.name,Bus.ofArray (wireRange start d.width)⟩ :: statePorts rest (start+d.width)

@[simp] theorem stateNodes_size (name : String) (first count : Nat) :
    (stateNodes name first count).size = count := by simp [stateNodes]

@[simp] theorem addStateNodes_size (ctx : Context) (name : String) (first count : Nat) :
    (addStateNodes ctx name first count).builder.circuit.nodes.size =
      ctx.builder.circuit.nodes.size+count := by simp [addStateNodes]

theorem append_stateNodes_succ (ctx : Context) (name : String) (first count : Nat) :
    addStateNodes {ctx with builder := pushed ctx.builder (.state name first)}
      name (first+1) count = addStateNodes ctx name first (count+1) := by
  simp only [addStateNodes,pushed]
  congr 3
  apply Array.toList_inj.mp
  simp [stateNodes,List.range'_succ,List.append_assoc]

theorem stateNodes_only (name : String) (first count : Nat) :
    ∀ node ∈ (stateNodes name first count).toList, isStateNode node = true := by
  intro node member
  simp only [stateNodes,List.toList_toArray,List.mem_map] at member
  obtain ⟨bit,_,rfl⟩ := member
  rfl

theorem countP_only_states (nodes : List Node)
    (onlyStates : ∀ node ∈ nodes, isStateNode node = true) :
    nodes.countP isStateNode = nodes.length := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.countP_cons,onlyStates node (by simp),if_true,
      List.length_cons,ih (fun node member => onlyStates node (List.mem_cons_of_mem _ member))]

@[simp] theorem stateCount_addStateNodes (ctx : Context) (name : String) (first count : Nat) :
    stateCount (addStateNodes ctx name first count).builder.circuit.nodes =
      stateCount ctx.builder.circuit.nodes + count := by
  simp only [stateCount,addStateNodes,Array.toList_append,List.countP_append]
  rw [countP_only_states _ (stateNodes_only name first count)]
  simp

/-- The original evaluator consumes exactly one state bit per state node. -/
theorem fold_stateCount (inputs states : Array Bool) (nodes : List Node) (st : EvalState) :
    (nodes.foldl (evalStep inputs states) st).2.1 =
      st.2.1 + nodes.countP isStateNode := by
  induction nodes generalizing st with
  | nil => simp
  | cons node rest ih =>
    rw [List.foldl_cons,ih]
    cases node <;> simp [evalStep,isStateNode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem fold_stateOnly_at (inputs states : Array Bool) (nodes : List Node) (st : EvalState)
    (onlyStates : ∀ node ∈ nodes, isStateNode node = true)
    (i : Nat) (bound : i < nodes.length) :
    arrayValues (nodes.foldl (evalStep inputs states) st).2.2 (st.2.2.size+i) =
      states[st.2.1+i]?.getD false := by
  induction nodes generalizing st i with
  | nil => simp at bound
  | cons node rest ih =>
    have head := onlyStates node (by simp)
    have tail : ∀ node ∈ rest, isStateNode node = true :=
      fun node member => onlyStates node (List.mem_cons_of_mem _ member)
    cases node with
    | const => simp [isStateNode] at head
    | input => simp [isStateNode] at head
    | nand => simp [isStateNode] at head
    | state name bit =>
      cases i with
      | zero =>
        simp only [Nat.add_zero,List.foldl_cons]
        rw [fold_keeps inputs states rest (evalStep inputs states st (.state name bit))
          st.2.2.size (by simp [evalStep])]
        simp [evalStep,arrayValues]
      | succ i =>
        have bound' : i < rest.length := by simpa using bound
        have result := ih (evalStep inputs states st (.state name bit)) tail i bound'
        simpa [List.foldl_cons,evalStep,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

/-- Appended state labels do not determine the source position: the number of
preceding state nodes does, independently of inputs or NANDs in that prefix. -/
theorem evaluate_appended_stateNodes (before : Circuit) (name : String) (first count : Nat)
    (inputs states : Array Bool) (i : Nat) (bound : i < count) :
    arrayValues (Backend.evaluate
      {before with nodes := before.nodes ++ stateNodes name first count} inputs states)
        (before.nodes.size+i) = states[stateCount before.nodes+i]?.getD false := by
  rw [evaluate_eq_fold,Array.toList_append,List.foldl_append]
  have result := fold_stateOnly_at inputs states (stateNodes name first count).toList
    (before.nodes.toList.foldl (evalStep inputs states) ⟨0,0,#[]⟩)
    (stateNodes_only name first count) i (by simpa using bound)
  simpa only [fold_size,Array.size_empty,Nat.zero_add,Array.length_toList,
    fold_stateCount,stateCount] using result

theorem stateWireRange_value (ctx : Context) (name : String) (width : Nat)
    (inputs states : Array Bool) :
    busWord width (Bus.ofArray (wireRange ctx.builder.circuit.nodes.size width))
      (contextValues inputs states (addStateNodes ctx name 0 width)) =
        inputSlice states (stateCount ctx.builder.circuit.nodes) width := by
  rw [inputSlice_eq_bitsValue]
  unfold busWord
  congr 1
  simp only [bits_ofArray,wireRange,List.toList_toArray,List.range'_eq_map_range,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact evaluate_appended_stateNodes ctx.builder.circuit name 0 width inputs states i
    (List.mem_range.mp hi)

end LeanEDA.StateInitialization
