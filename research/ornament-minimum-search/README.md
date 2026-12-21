# Correctness steps for the ornament minimum search

Lean verifies that the recursive search in the frozen target either finds an attained minimum among its feasible branches or reports that no branch is feasible, for any supplied list of base orders. It also verifies that each vertex weight is affine in the base order. Once the order exceeds twice a common bound on the intercepts, the weight signs and the partition by weight magnitude stabilize.

The remaining proof must show that the branches enumerate every simple orientation and that the proposed cutoff preserves feasibility, including the balance equations at each attachment and the constraint on the largest magnitude.

The source is Question 1.11 of Aceska, Lort, Ripperger and Wilcher. The prior scaled-site result gives the eventual exact minimum for the stated range of orders when the site count is divisible by three. Its range is narrower than the question in this repository. [Source edition](https://arxiv.org/pdf/2611.10196v1) · [Scaled-site result](https://github.com/the-omega-institute/trureturing/blob/f5d892b5cbf650855a4b66aaf334c7e364f9f8f2/Problems/aceska-lort-ripperger-wilcher-scaled-site-counts.md)

## Verification

From the repository root, with the pinned Lean environment and mathlib cache available, run

```sh
set -eu
repo_root="$(pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp "$repo_root/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$repo_root/research/ornament-minimum-search/"*.lean "$build_dir/"
cd lean/environment
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target SearchMinimum AffineCutoff WeightGrouping; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
' sh "$build_dir"
```

The axiom audits in Lean 4.35.0 report `propext`, `Classical.choice` and `Quot.sound`.

Original research and exposition are provided under CC BY 4.0.
