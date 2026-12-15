# Third-party code in this folder

The eight `.lean` files here are copies from

    https://github.com/jsamar/erdos36-upper-bound-lean4
    commit 57b2c92af632a1754383cea0808d40269a74fb44
    Copyright 2026 J. P. Samar. Licensed under Apache-2.0 (see LICENSE-Apache-2.0).

Seven are unchanged. `Defs.lean` was modified by Spike on 12 Dec 2026: its header now names its
source, and the unused constants `ubExact` and `ubDecimal` (the bound of Samar's own N = 9,633,792
witness) were removed. Its three definitions are verbatim from Samar's `Challenge.lean`, copied
unchanged to `../reference/Challenge.lean` (SHA-256 3989155de2a4960fcd9f9832cedc406ee07cf7978212489d0912629f2dc811da).

Files: Defs.lean, Kronecker.lean, FermatNTT.lean, StepBridge.lean, DiscreteBridge.lean,
DirectConv.lean, DirectConvFast.lean, DirectConvZip.lean.

They hold the definitions (`IsValidWitness`, `OverlapInt`), the bridge from a step function to its
integer cross-correlation, and the general theorem `master_direct_certificate`.
Samar's own witness data (`DirectData/`, `DirectCert/`) is not copied: `../SpikeErdos36/` holds
Spike's numbers instead, written by `../gen_lean.py`.
