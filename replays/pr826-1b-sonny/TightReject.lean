/- Modified 2026-12-14 for an exact endpoint check using the original 16 certificates. -/
/-
Copyright 2026 J. P. Samar and The Erdos36LowerBound Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module
public import Erdos36LowerBound.Certs.Leaf0Data
@[expose] public section
namespace Erdos36.CertKernel
def tightNum : Int := Int.ofNat 4017736094050464
def tightDen : Int := Int.ofNat 10555311617942400
def checkTightScalar (sp : LeafSpec) (cutCost6 : Nat) : Bool :=
  let n := sp.n
  let h := n / 2
  if !(2 <= n && n <= 500 && n % 2 == 0 && 0 < sp.hLoDen && 0 < sp.hHiDen &&
        (sp.varNum12 == 5 || sp.varNum12 == 8)) then false
  else if !(checkChunkLengths 32 (2 * n + 1) sp.muChunks &&
            checkChunkLengths 16 (h + 1) sp.lamChunks &&
            checkChunkLengths 16 (h + 1) sp.nuChunks &&
            checkChunkLengths 16 h sp.tChunks) then false
  else if !(sp.hLoNum * sp.hHiDen < sp.hHiNum * sp.hLoDen) then false
  else if !checkTChunks sp then false
  else
    let (okV4, sumX, sum6jX) := checkV4Lags sp 0 sp.xLags
    if !okV4 then false
    else
      let mu0 := getMu sp n
      let negMu0 : Nat := if mu0 < 0 then (-mu0).toNat else 0
      if !(2 * sum6jX <= n * sp.thetaNat + 2 * negMu0) then false
      else
        let twoNpos := sumNatBounded32 (2 * n + 1) (fun k =>
          let w : Nat := if k == 0 || k == 2 * n then 1 else 2
          let m := getMu sp k
          let p : Nat := if 0 < m then m.toNat else 0
          w * p)
        if !(4 * sumX < twoNpos) then false
        else
          let twoDenom : Int := Int.ofNat (twoNpos - 4 * sumX)
          let lam0 := getLam sp 0
          let lamMid := getLam sp h
          let innerLamPairs := sumNatBounded16 (h - 1) (fun k => getLam sp (k + 1))
          let sumLamInner : Nat := 2 * innerLamPairs + lamMid
          let trWCNum := computeTrWCNum sp
          let nI : Int := Int.ofNat n
          let n2 : Int := nI * nI
          let baseNum : Int :=
            2 * nI * trWCNum
            - 12 * n2 * Int.ofNat sp.g0Nat
            - n2 * Int.ofNat sp.g2Nat
            - 8 * n2 * Int.ofNat lam0
            - 12 * n2 * Int.ofNat sumLamInner
            - Int.ofNat sp.varNum12 * Int.ofNat sp.alpNat
            - 2 * n2 * Int.ofNat cutCost6
          let e0 : Nat := if lam0 < sp.thetaNat then sp.thetaNat - lam0 else 0
          let eMid : Nat := if lamMid < sp.thetaNat then sp.thetaNat - lamMid else 0
          let ePairs : Nat := sumNatBounded16 (h - 1) (fun k =>
            let lv := getLam sp (k + 1)
            if lv < sp.thetaNat then sp.thetaNat - lv else 0)
          let threeEth : Int := Int.ofNat (2 * e0 + 6 * ePairs + 3 * eMid)
          let checkEnd (pNat qNat : Nat) : Bool :=
            let pI : Int := Int.ofNat pNat
            let qI : Int := Int.ofNat qNat
            let q2 : Int := qI * qI
            let endNum : Int :=
              baseNum * q2 - 12 * n2 * Int.ofNat sp.alpNat * (pI * pI) + 12 * n2 * sp.betInt * pI * qI
            tightNum * (24 * n2 * q2 * twoDenom) <= tightDen * (endNum - 4 * n2 * q2 * threeEth)
          checkEnd sp.hLoNum sp.hLoDen && checkEnd sp.hHiNum sp.hHiDen

end Erdos36.CertKernel

open Erdos36
set_option maxHeartbeats 1000000
theorem rejects_increment :
    CertKernel.checkTightScalar Certs.Leaf0.spec Certs.Leaf0.cutCost6 = false := by decide
#print axioms rejects_increment
