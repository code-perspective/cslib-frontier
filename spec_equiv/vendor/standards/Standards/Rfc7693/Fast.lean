import Standards.Basic.Recompile
import Standards.Rfc7693.Lemmas

/-! Compiled code cuts the padded input into blocks in linear time. -/
namespace Standards.Rfc7693

def blocks.fast [Flavor] (key data : Bytes) : Vector (Vector Byte bb) (dd key.length data.length) :=
  let D := (pad key ++ data).toArray
  .ofFn fun i => .ofFn fun k => D[bb * i + k]?.getD 0

@[csimp] theorem blocks.eq_fast : @blocks = @blocks.fast := by
  funext V key data; ext i hi : 1; simp [getElem_blocks, blockAt, blocks.fast]

recompile digest BLAKE2b.bytes BLAKE2s.bytes id_blake2b160 id_blake2b256 id_blake2b384 id_blake2b512
  id_blake2s128 id_blake2s160 id_blake2s224 id_blake2s256

end Standards.Rfc7693
