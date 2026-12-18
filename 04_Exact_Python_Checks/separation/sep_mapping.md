# Optional dual check

Python 3.10+, standard library, no optimization: `python -I -S -B checks_separation.py`.
The optional directory is self-contained. Its PASS covers the lower floor in the pure class only, subject to the accompanying analytic argument. Compare against the physical result separately. This check needs neither a physical witness nor a trial upper comparison for the pure class.
The source archive (SHA-256 be8ebcd2504402aea4101f165a02b43b654a570a9d4f1cef9535c226020e7d78) is not read at runtime.
The following is the complete imported subset. For each Python file the only edits are replacing each internal `from NAME import` by `from sep_NAME import`. Original MIT notice and witness retained byte for byte. New entry point checks source integrity then replays both engines, eight mutations and a one-tick overclaim. No saved transcript is used.

Original | Original SHA-256 | Local | Local SHA-256
---|---|---|---
producer/kernels.py | 4ab837f33d279fc9e99972ad501817414a36efde0cbd27e419cd312f8ca46da4 | sep_kernels.py | 4ab837f33d279fc9e99972ad501817414a36efde0cbd27e419cd312f8ca46da4
producer/dual.py | d465768d2041fb841517b7378c848d40a608bd08b6ac6ead8857b0d3bac4122a | sep_dual.py | 750367e21213cfccd75a9b27234ef867a1e91361b37d0d7d8ccca3ff43c3ff4e
producer/dual_controls.py | 9af3b0a90644dc988a9604fb9839df6dc85408d82a1e96f294144a2db7ba7e04 | sep_dual_controls.py | 507ed3bdfe869baa9f5d1cc5cb99f58adff41205c115c6d2b932b8eded3e364e
referee/calc.py | d07c60ad745fc85f043742cfd83fa710f37328261d01c81239955e3e06548f1c | sep_calc.py | d07c60ad745fc85f043742cfd83fa710f37328261d01c81239955e3e06548f1c
referee/spectral.py | 2af2b61843485433f5debea29e31c0e7cac93a4b6283703675f07cab97d6cb6e | sep_spectral.py | a13910e8d918b29f1766084aa2bcd602b09fa34d0f26bc6e00ceba702a437918
referee/taper.py | 2a6d1248719039dc53b9b7216c08b7c9f6287570fd665b3453c2b2b9b264c11e | sep_taper.py | 15615cca505aa388da07f7070b5583d4d06759a754b8400e74d1b865b8f3a03a
data/dual_witness.json | b24a710e78640515c8ea13c05732998f1b658a8a18bcffb72efb714c28f09bdc | sep_dual_witness.json | b24a710e78640515c8ea13c05732998f1b658a8a18bcffb72efb714c28f09bdc
LICENSE | 9f1abe28a25b5f6f95c58a81a647de3fa72ff6388d228c59bddd079255709989 | sep_LICENSE | 9f1abe28a25b5f6f95c58a81a647de3fa72ff6388d228c59bddd079255709989
