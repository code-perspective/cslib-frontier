import Standards.Fips203.Lemmas
import Standards.Rfc10024

/-! The parts of a concatenation, and the agreement of both sides. -/
namespace Standards.Rfc10024
open Fips203 Rfc9846

theorem Order.split_join {a b : Nat} (o : Order) (x : Vector Byte a) (y : Vector Byte b) (h) :
    o.split a b (o.join x y) h = (x, y) := by
  cases o <;> simp [split, join, ← Vector.toList_inj, Vector.toList_cast, List.take_of_length_le]

theorem Order.join_split {a b : Nat} (o : Order) (X h) : (o.join (o.split a b X h).1 (o.split a b X h).2).toList = X := by
  cases o <;> simp [split, join, Vector.toList_cast, List.take_of_length_le (l := List.drop ..), h]

/-- The sizes of the client's share, the server's share and the shared secret, and those of their parts. -/
theorem sizes : let groups := [X25519MLKEM768, SecP256r1MLKEM768, SecP384r1MLKEM1024]
    groups.map (fun G => (G.ekLength + G.ECDHE.shareLength, G.cLength + G.ECDHE.shareLength, 32 + G.ECDHE.secretLength)) =
      [(1216, 1120, 64), (1249, 1153, 64), (1665, 1665, 80)] ∧
    groups.map (fun G => (G.ekLength, G.cLength, G.ECDHE.shareLength, G.ECDHE.secretLength)) =
      [(1184, 1088, 32, 32), (1184, 1088, 65, 32), (1568, 1568, 97, 48)] := by
  decide +kernel

/-- What each side computes from a share of the other. -/
theorem HybridGroup.server_clientShare (G : HybridGroup) {ek a b m he K c Z}
    (mlkem : ML_KEM.Encaps (P := G.MLKEM) ek m he = some (some (K, c)))
    (ecdhe : G.ECDHE.sharedSecret b (G.ECDHE.key_exchange a) = some Z) :
    G.server b (G.clientShare ek a) m = some (some (G.serverShare c b, G.sharedSecret K Z)) := by
  have split (h) : G.order.split _ _ (G.clientShare ek a) h = _ := G.order.split_join ..
  simp [server, split, he, ecdhe, mlkem]

theorem HybridGroup.client_serverShare (G : HybridGroup) {dk a b hd K c Z}
    (mlkem : ML_KEM.Decaps (P := G.MLKEM) dk c hd = some K)
    (ecdhe : G.ECDHE.sharedSecret a (G.ECDHE.key_exchange b) = some Z) :
    G.client dk a (G.serverShare c b) hd = some (some (G.sharedSecret K Z)) := by
  simp only [client, serverShare, Order.split_join]
  rw [dif_no (by simp)]
  simp [ecdhe, mlkem]

theorem HybridGroup.sharedSecret_inj (G : HybridGroup) {K K' Z Z'} :
    G.sharedSecret K Z = G.sharedSecret K' Z' ↔ K = K' ∧ Z = Z' := by
  refine ⟨fun h => Prod.mk.inj ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [← G.order.split_join K Z (by simp), ← G.order.split_join K' Z' (by simp)]
  simp only [sharedSecret] at h
  simp only [h]

end Standards.Rfc10024
