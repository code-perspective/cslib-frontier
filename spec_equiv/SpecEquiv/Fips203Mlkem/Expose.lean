/-
Copyright (c) 2026 CslibFrontier Contributors.
Reference specifications in `Standards.*`:
  Copyright (c) 2026 Anthropic PBC (MIT OR CC0-1.0, commit a9d52cd52f439085d5bcb306a8c318cd258878e9).
-/

module

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.CiphertextEncoding
import all CslibFrontier.Crypto.Computational.SIS.MLKEM.CiphertextEncoding
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.ByteEncoding
import all CslibFrontier.Crypto.Protocols.KEM.MLKEM.ByteEncoding

/-!
# Narrow Unfolding Lemmas for Private Codec Helpers

`CiphertextEncoding.lean` and `ByteEncoding.lean` are `module` files whose internal helper
definitions (`encodeCiphertextParts`, `partsEquiv`, `keyPolyEquiv`) are `private`.
This module uses narrowly scoped `import all` solely to expose propositional unfolding
equalities for `byteEncodeCiphertext` and `byteEncodeEncapsKeyFixed` across the three
standardized FIPS 203 parameter sets (`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`),
without modifying any file under `CslibFrontier/`.
-/

namespace SpecEquiv.Fips203Mlkem

open Cslib.Crypto.MLKEM

public theorem byteEncodeCiphertext_mlkem512_eq (h : mlkem512.IsStandard)
    (ct : Ciphertext mlkem512) :
    byteEncodeCiphertext h ct =
      Fin.append
        (byteEncodeVector ⟨10, by decide, by decide⟩ 2 fun i =>
          (finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv (ct.1 i))
        (byteEncode ⟨4, by decide, by decide⟩
          ((finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv ct.2)) := by
  rfl

public theorem byteEncodeCiphertext_mlkem768_eq (h : mlkem768.IsStandard)
    (ct : Ciphertext mlkem768) :
    byteEncodeCiphertext h ct =
      Fin.append
        (byteEncodeVector ⟨10, by decide, by decide⟩ 3 fun i =>
          (finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv (ct.1 i))
        (byteEncode ⟨4, by decide, by decide⟩
          ((finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv ct.2)) := by
  rfl

public theorem byteEncodeCiphertext_mlkem1024_eq (h : mlkem1024.IsStandard)
    (ct : Ciphertext mlkem1024) :
    byteEncodeCiphertext h ct =
      Fin.append
        (byteEncodeVector ⟨11, by decide, by decide⟩ 4 fun i =>
          (finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv (ct.1 i))
        (byteEncode ⟨5, by decide, by decide⟩
          ((finCongr rfl).arrowCongr (ZMod.ringEquivCongr (by decide)).toEquiv ct.2)) := by
  rfl

public theorem byteEncodeEncapsKeyFixed_mlkem512_eq (h : mlkem512.IsStandard)
    (ek : EncapsKey mlkem512) :
    byteEncodeEncapsKeyFixed h ek =
      Fin.append
        (byteEncodeVector width12 2 fun i =>
          (finCongr rfl).arrowCongr (ZMod.ringEquivCongr rfl).toEquiv (ek.t i))
        ek.rho := by
  rfl

public theorem byteEncodeEncapsKeyFixed_mlkem768_eq (h : mlkem768.IsStandard)
    (ek : EncapsKey mlkem768) :
    byteEncodeEncapsKeyFixed h ek =
      Fin.append
        (byteEncodeVector width12 3 fun i =>
          (finCongr rfl).arrowCongr (ZMod.ringEquivCongr rfl).toEquiv (ek.t i))
        ek.rho := by
  rfl

public theorem byteEncodeEncapsKeyFixed_mlkem1024_eq (h : mlkem1024.IsStandard)
    (ek : EncapsKey mlkem1024) :
    byteEncodeEncapsKeyFixed h ek =
      Fin.append
        (byteEncodeVector width12 4 fun i =>
          (finCongr rfl).arrowCongr (ZMod.ringEquivCongr rfl).toEquiv (ek.t i))
        ek.rho := by
  rfl

end SpecEquiv.Fips203Mlkem
