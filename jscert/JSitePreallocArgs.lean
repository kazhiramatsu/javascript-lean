import JSitePreallocSelect

/-!
Two-slot argument binding reads the first two entries, pads omissions
with undefined, and discards later arguments. With the receiver this
recovers all parts of the full call, not just its dispatch address.
-/
namespace JsProof.JSCert.Typed.Invariant.Preallocated
open Concrete Total Total.Heap Values Window Routing
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {p q receiver : E .t_value} {args : E (.seq .t_value)}
  {cfg : Input} {s : State} {ctx : Typed.Context} {out : E .t_out}
  {code : E .t_ext_expr} {a b : T}

def two (p q : E .t_value) := F.sym47 p (F.sym47 q F.nil_0)

theorem cons_eq {x : E .t_value} {xs : E (.seq .t_value)}
    (ok : x.val.ok = true) (rest : xs.val.ok = true) :
    (F.sym47 x xs).val = ls (x.val :: xs.val.args) :=
  compute_eq (k:="::") r47 (both_ok ok rest) rfl

theorem one_eq (ok : p.val.ok = true) : (F.sym47 p F.nil_0).val = ls [p.val] := by
  have nil := WithStmt.nil_eq .t_value
  rw [cons_eq ok (xs:=F.nil_0) (by rw [nil]; simp [nilV,atom,T.ok]),nil]
  rfl

theorem two_eq (left : p.val.ok = true) (right : q.val.ok = true) :
    (two p q).val = ls [p.val,q.val] := by
  unfold two
  rw [cons_eq left (xs:=F.sym47 q F.nil_0) (by rw [one_eq right]; simp [ls,T.ok,right]),
    one_eq right]
  rfl

theorem arguments (guard : holds (F.arguments_from_2 args (two p q))) :
    p.val = args.val.args.headD undef ∧ q.val = args.val.args.tail.headD undef := by
  obtain ⟨_,wanted,pref⟩ := (Arguments.from_iff args (two p q)).mp guard
  have clean := Site.inputs "::" [p.val,(F.sym47 q F.nil_0).val] wanted.2
  have tail := Site.inputs "::" [q.val,(@F.nil_0 .t_value).val] (Site.first (Site.rest clean))
  rw [two_eq (Site.first clean) (Site.first tail)] at pref
  obtain ⟨first,rest⟩ := Arguments.cons_iff.mp pref
  exact ⟨first,(Arguments.cons_iff.mp rest).1⟩

theorem bind (safe : args.val.ok = true) (left : p.val.ok = true) (right : q.val.ok = true)
    (first : p.val = args.val.args.headD undef)
    (second : q.val = args.val.args.tail.headD undef) :
    holds (F.arguments_from_2 args (two p q)) := by
  apply (Arguments.from_iff args (two p q)).mpr
  refine ⟨⟨args.property,safe⟩,⟨(two p q).property,?_⟩,?_⟩
  · rw [two_eq left right]; simp [ls,T.ok,left,right]
  · rw [two_eq left right]
    exact Arguments.cons_iff.mpr ⟨first,Arguments.cons_iff.mpr ⟨second,.stop⟩⟩

theorem code_eq {callee : E .t_prealloc} {i}
    (addr : callee.val = loc i) (ok : receiver.val.ok = true) (safe : args.val.ok = true) :
    (F.spec_call_prealloc_3 callee receiver args).val =
      .node "spec_call_prealloc" [loc i,receiver.val,args.val] := by
  change op {} "spec_call_prealloc" [callee.val,receiver.val,args.val] = _
  rw [addr]
  exact node_eq r655 (by simp [loc,T.ok,ok,safe])

end JsProof.JSCert.Typed.Invariant.Preallocated
