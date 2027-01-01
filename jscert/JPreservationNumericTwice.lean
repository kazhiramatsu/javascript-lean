import JPreservationNumericCast

/-!
The general convert-twice continuation. The first computation may
change the state. The second starts with that exact state and the
result carries its final state. This covers the normal-value paths
without equating the stores or reversing the conversion order.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

abbrev Reply := E (.reply (.pair .t_value .t_value))
abbrev Request := E (.request (.pair .t_value .t_value))

variable {q : Request} {r : Reply} {start mid post : St}

theorem emit_slot (state : StateOK st.val) {x : E .t_value} (value : Value st.val x.val) :
    (F.out_ter_2 st x).val = normalOut st.val x.val := by
  have raw : Value st.val (asVal x.val) := by rw [Shape.canonical x.property]; exact value
  exact (emit_value state raw).trans (by rw [Shape.canonical x.property])

theorem emit_pair (state : StateOK s) (xok : a.ok = true) (yok : b.ok = true) :
    op {} "ret" [s,op {} "," [a,b]] = answer s (pair a b) := by
  rw [node_eq r42 (both_ok xok yok)]
  exact compute_eq r486 (both_ok state.clean (by simp [T.ok,xok,yok])) rfl

theorem paired (state : StateOK post.val) (left : a.ok = true) (right : Value post.val b)
    (run : Execution.Derives cfg (.spec mid cx q r))
    (code : q.val = .node "spec_convert_twice_2" [a,normalOut post.val b]) :
    r.val = answer post.val (pair a b) := by
  cases at_spec_convert_twice_2 run code (quiet_normal rfl state (.value right)) with
  | red_spec_convert_twice_2 _ _ _ x y =>
    obtain ⟨raw,eq⟩ := pair_args (unwrap r671 code).2
    obtain ⟨store,val⟩ := Local.received state right eq
    change op {} "ret" [_,op {} "," [x.val,y.val]] = _
    rw [raw,store,val]
    exact emit_pair state left right.clean

theorem second (middle : StateOK mid.val) (left : Value mid.val a)
    (final : StateOK post.val) (right : Value post.val b)
    (after : Response cfg mid cx v (normalOut post.val b))
    (run : Execution.Derives cfg (.spec start cx q r))
    (code : q.val = .node "spec_convert_twice_1" [normalOut mid.val a,v]) :
    r.val = answer post.val (pair a b) := by
  cases at_spec_convert_twice_1 run code (quiet_normal rfl middle (.value left)) with
  | red_spec_convert_twice_1 _ cell _ x e o _ step child =>
    obtain ⟨eq,input⟩ := pair_args (unwrap r670 code).2
    obtain ⟨store,raw⟩ := Local.received middle left eq
    have same : cell = mid := Subtype.ext store
    subst cell
    have next := after.force step input
    apply paired final left.clean right child
    change op {} "spec_convert_twice_2" [x.val,o.val] = _
    rw [raw,next]
    exact node_eq r671 (both_ok left.clean (normal_ok final right))

theorem convert (middle : StateOK mid.val) (left : Value mid.val a)
    (final : StateOK post.val) (right : Value post.val b) (lOk : l.ok = true) (vOk : v.ok = true)
    (first : Response cfg st cx l (normalOut mid.val a))
    (after : Response cfg mid cx v (normalOut post.val b)) :
    Query cfg st cx (.pair .t_value .t_value)
      (.node "spec_convert_twice" [l,v]) (answer post.val (pair a b)) := by
  constructor
  · obtain ⟨e1,_,x1,_,_⟩ := first.existsRun
    obtain ⟨e2,_,x2,_,_⟩ := after.existsRun
    let p : E .t_value := ⟨a,left.typed⟩
    let q : E .t_value := ⟨b,right.typed⟩
    refine ⟨F.spec_convert_twice_2 e1 e2,F.ret_2 post (F.sym42 p q),?_,
      emit_pair final left.clean right.clean,
      .red_spec_convert_twice _ _ _ _ (F.out_ter_2 mid p) _
        ((first.iff x1).mpr (emit_slot middle left))
        (.red_spec_convert_twice_1 _ _ _ _ _ (F.out_ter_2 post q) _
          ((after.iff x2).mpr (emit_slot final right))
          (.red_spec_convert_twice_2 _ _ _ _ _))⟩
    change op {} "spec_convert_twice" [e1.val,e2.val] = _
    rw [x1,x2]; exact node_eq r669 (both_ok lOk vOk)
  · intro req reply run code
    cases at_spec_convert_twice run code (quiet rfl) with
    | red_spec_convert_twice _ _ e1 e2 o _ step child =>
      obtain ⟨firstCode,lastCode⟩ := pair_args (unwrap r669 code).2
      have result := first.force step firstCode
      apply second middle left final right after child
      change op {} "spec_convert_twice_1" [o.val,e2.val] = _
      rw [result,lastCode]
      exact node_eq r670 (both_ok (normal_ok middle left) vOk)

end JsProof.JSCert.Typed.Invariant.Numeric
