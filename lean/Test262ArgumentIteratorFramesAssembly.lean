import Test262ArgumentIteratorFrames

/-! One small closed execution equality per function. The recombined
proof retains exactly the parsed function order, inputs and source. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArgumentIteratorFrames

theorem plain_join {a b} (ha : plain a = true) (hb : plain b = true) :
    plain (a ++ b) = true := by
  unfold plain at *
  rw [SmScanner.bytes_append,List.all_append,ha,hb]
  rfl

theorem plain_before {a : SmScanner.Piece} {b} (ha : plain a.text = true)
    (hb : plain b = true) : plain (a.before b) = true := by
  apply plain_join ha
  unfold SmScanner.Piece.gap
  split
  · exact plain_join (a:="\n") rfl hb
  · exact hb

theorem empty_calls (q) : calls q [] = true := rfl

theorem more_calls (q b bs) (one : invoke q b = some true) (rest : calls q bs = true) :
    calls q (b :: bs) = true := by
  rw [calls,one,rest]; rfl

theorem empty_groups : check [] = true := rfl

theorem more_groups (q bs other gs)
    (loop : order (List.length bs) = true)
    (items : calls q bs = true)
    (foreign : probe q.unpack other = true)
    (remaining : check gs = true) :
    check (⟨q,bs,other⟩ :: gs) = true := by
  change (order bs.length && (calls q bs && probe q.unpack other) && check gs) = true
  rw [loop,items,foreign,remaining]
  rfl

end JsProof.Test262.ArgumentIteratorFrames
