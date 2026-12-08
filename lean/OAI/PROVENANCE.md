# OpenAI math source subset

The source under Analysis/LienardCycles comes from OpenAI's openai/math,
commit 231fff3d84657fd4e36282e32c099d048bbe6b68, directory
lean/OAI/Analysis/LienardCycles. This subset is the 78-module transitive
import closure of CurvatureComparison, PositiveFit, and PositiveTransport.
LICENSE is the original Apache License, version 2.0.

[Source tree](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/LienardCycles)

Upstream used Lean 4.34.1. Changes tagged Perko/mathlib 4.36 adapt proof
elaboration to this project's pinned Lean/mathlib 4.36.0 without changing
the theorem statements. The Perko-specific interfaces are in
Perko/QuadraticModel.lean and Perko/FitTransport.lean. The latter also
adapts the local chain rule of upstream ActualFitTransport.lean.
