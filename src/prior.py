"""Initialize V89 without requiring a private training corpus."""

import os
from pathlib import Path
import numpy as np
import learning87 as ml


def zero_head(columns):
    """Zero-mean prior. Online residuals and mapper feedback stay enabled."""

    def predict(batch):
        shape = (len(batch), columns)
        return np.zeros(shape), np.zeros(shape)

    return predict


def initialize(agent, first, limits, variant):
    agent.variant = variant
    agent.first = first
    agent.limits = limits
    folder = os.environ.get("LEANSYNTH_MODEL")
    if not folder:
        agent.tag = "online"
        agent.digest = ml.sig(b"online-v1")
        agent.graph = np.zeros(ml.DIMS)
        agent.ppa, agent.policy = zero_head(2), zero_head(1)
        return

    path = Path(folder)
    agent.tag = "deploy"
    data = (path / "deploy.json").read_bytes()
    agent.digest = ml.sig(data)
    model = ml.loadmodel(path, agent.tag, agent.digest)
    if model.get("tag") != agent.tag:
        raise ValueError("expected deploy.json with tag 'deploy'")
    graph = ml.features(first["sha256"], str(first["path"]))
    agent.graph = ml.enc.encode(graph[None], model["encoder"])[0]
    agent.ppa = ml.Head(model["ppa"])
    agent.policy = ml.Head(model["policy"])
