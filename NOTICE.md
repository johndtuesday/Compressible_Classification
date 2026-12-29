# Source record and attribution

The accompanying manuscript is John A. Evans, *Universal placement/material layout pairs for compressible anisotropic solids* (December 2026, revised December 29). The paper directory contains the revised 43-page PDF, its TeX inputs, and editable TikZ illustrations. The revision adds the Lean formalization note on page 42 and updated bibliographic references and GitHub links to the three preceding manuscripts. The numbering of the mathematical results and all Lean source files are unchanged from Stage 06.

| Current file | SHA-256 |
| --- | --- |
| paper/Universal_Compressible.pdf | `bf149b3dd3853ce37225397f6028eaabc9a8920e025667a3686f6d1c7a4223a8` |
| Universal_Compressible_Source.zip (separate manuscript source archive) | `fdd35fa3ce8af97f2587f45915d5ab9b082b027f9eb47850ce4e9aab7ec0738a` |

The following digests identify the original manuscript snapshot used in the development of Stage 06. They are retained for provenance, not as checksums of the revised manuscript.

| Original file | SHA-256 |
| --- | --- |
| Universal_Compressible.pdf | `01b09b3d33e1c9ac821fd6507ea26d8138e1cac800b357c845ed7185a81c094d` |
| Universal_Compressible_Source.zip | `4330df709954fa017065816251f0e8258d533e0351f4b93e8071ddea0e72065e` |

The isotropic proof adapts parts of [John A. Evans's Lean development](https://github.com/johndtuesday/Ericksen_Classification/blob/main/lean/Ericksen/Compressible.lean) under [Apache 2.0](LICENSES/Apache-2.0.txt). The upstream file used here has SHA-256 `46d5ab17be7be7f3646c896218b162d4425d53e4d6e7432f008add1f0a482768`. Changes include a standalone treatment of neighborhoods, placement gradients and trial energies, removal of the parent chart dependency, and integration with the new layout proofs. The version pins follow that project's Lean toolchain and dependency manifest. The other development was prepared with ChatGPT for this manuscript. The licensing terms for the present distribution are given in [LICENSE.md](LICENSE.md).
