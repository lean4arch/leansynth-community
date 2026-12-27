SHELL := /bin/bash
CXX ?= g++
CXXFLAGS ?= -O3
PYTHON ?= python3
export PYTHONPATH := $(CURDIR)/src
export PYTHONDONTWRITEBYTECODE := 1
export OPENBLAS_NUM_THREADS := 1
export OMP_NUM_THREADS := 1
export MKL_NUM_THREADS := 1
export LS80_CACHE := $(CURDIR)/build/cache
PHASES := 77 79 80 81 82 84 85
PROGRAMS := $(addprefix src/bin/phase,$(PHASES)) src/timing/sta77 src/bin/techmap src/bin/phase_generic

.PHONY: generic

.PHONY: all tools prepare test smoke check lean check-lean check-rtl dist check-kernel check-ui
all: prepare

tools: $(PROGRAMS)

generic: tools build/cache/polish80

build/cache/polish80: src/polish80.cpp src/timing/sta71.cpp src/timing/prop71.inc
	@mkdir -p $(@D)
	$(CXX) -O2 -Isrc -std=c++17 $< -o $@

src/bin/techmap: src/techmap.cpp src/techrewrite.h src/techrecover.h src/techsearch.h
	@mkdir -p $(@D)
	$(CXX) $(CXXFLAGS) -std=c++17 $< -o $@

src/bin/phase%: src/native/phase%.cpp
	@mkdir -p $(@D)
	$(CXX) $(CXXFLAGS) -std=c++17 $< -o $@

src/timing/sta77: src/timing/sta71.cpp src/timing/prop71.inc
	$(CXX) $(CXXFLAGS) -std=c++17 $< -o $@

prepare: tools
	$(PYTHON) -B src/cli.py prepare

check-kernel:
	$(PYTHON) -B tools/check_kernel.py
	$(PYTHON) -B tools/compile_rules.py --offline

.PHONY: check-theorems check-theorem-rtl
THEOREM_TOOLCHAIN ?= leanprover/lean4:v4.30.0
check-theorems:
	$(PYTHON) -B tools/compile_rules.py --toolchain $(THEOREM_TOOLCHAIN) --check
	$(PYTHON) -B -m unittest discover -s tests -p 'test_theorem*.py'

check-theorem-rtl: prepare lean
	$(PYTHON) -B tests/smoke_theorem.py

test: prepare check-kernel
	$(PYTHON) -B -m unittest discover -s tests -p 'test_*.py' -v

smoke: prepare
	$(PYTHON) -B tests/smoke.py

check-ui: prepare
	$(PYTHON) -B tests/smoke90.py

check: test smoke check-ui
	$(PYTHON) -B benchmarks/rtl/verify.py

lean:
	cd lean && lake build leaneda_native_v76
	ln -sfn leaneda_native_v76 lean/.lake/build/bin/leansynth-frontend

check-lean: lean
	cd lean && $(PYTHON) -B test_frontend.py
	cd lean && lake build LeanEDA && lake env lean CheckAxioms.lean

check-rtl: prepare lean
	$(PYTHON) -B tests/smoke_rtl.py

.PHONY: demo check-release
demo: prepare
	./demo

check-release: check lean check-theorem-rtl
	$(PYTHON) -B tests/smoke91.py
	$(PYTHON) -B benchmarks/epfl/verify.py
	$(PYTHON) -B benchmarks/technology/verify.py
	$(PYTHON) -B tools/privacy.py --source

.PHONY: check-privacy reproduce
check-privacy:
	$(PYTHON) -B tools/privacy.py --source --history

reproduce:
	$(PYTHON) -B benchmarks/rtl/reproduce.py --output build/reproduction $(REPLAY_ARGS)

dist: check-kernel
	$(PYTHON) -B tools/release.py
