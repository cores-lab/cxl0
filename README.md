# CXL0: A Programming Model for Disaggregated Memory over CXL

This repository contains the artifact accompanying the ASPLOS 2026 paper [**A Programming Model for Disaggregated Memory over CXL**](https://dl.acm.org/doi/10.1145/3779212.3790121).

## Structure

The artifact is split into two parts:

- `model/`: a Rocq specification with operational semantics and selected proofs.
- `variants/`: a collection of model variants for different hardware behaviors that can be checked with the FDR4 refinement checker.

## Requirements

To build and run the artifact, you will need:

- Rocq Platform installation
- GNU `make`
- FDR4 and the `refines` CLI tool

We have verified compatibility with the following versions of these tools:

```bash
$ make --version
GNU Make 4.4.1
$ coqc --version
The Coq Proof Assistant, version 8.17.1
compiled with OCaml 4.14.2
$ refines --version
4.2.7 (6ecbe5a21b71ab020e8fcaeccfe5ebaad0599f4f)
```

Install Rocq following the official [installation instructions](https://rocq-prover.org/install).
Install FDR4 following the official [installation instructions](https://cocotec.io/fdr/). You must have a valid license for your usage of FDR4.

## Reproduction

To reproduce the results from the paper, perform the following steps:

```bash
git clone https://github.com/cores-lab/cxl0.git
cd cxl0
make -C model
refines variants/cxl0.csp
```

## Citation

If you use this artifact, please cite the paper.

```bibtex
@inproceedings{cxl0-2026,
author    = {Assa, Gal and Lumme, Moritz and B\"{u}rgi, Lucas and Friedman, Michal and Lahav, Ori},
title     = {A Programming Model for Disaggregated Memory over CXL},
booktitle = {Proceedings of the 31st {ACM} International Conference on Architectural Support for Programming Languages and Operating Systems, Volume 2, {ASPLOS} 2026, Pittsburgh, PA, USA, March 22-26, 2026},
pages     = {41--58},
publisher = {{ACM}},
year      = {2026},
url       = {https://doi.org/10.1145/3779212.3790121},
doi       = {10.1145/3779212.3790121},
}
```

