import Test262DateInstantEdgeArithmetic

/-! Checked assertions over independently resolved lexical references.
For text equality the checker uses a sufficient condition: equal epochs
and a successful ISO render-and-parse check. Both zoned receivers are
allocated and observed independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateInstantEdge
open Objects Objects.Temporal
open TemporalDurationString (Epoch Stored Make)
open DateInstant (Good Extends Store)
open GeneratorMeta (key V)
open Values (Number Text)
set_option exponentiation.threshold 4096

inductive Op where
  | epoch (left right : String)
  | zoned (left right : String)
  | shift (x : String) (sub : Bool) (y : String) (expected : Option (String × Int))
  deriving Lean.ToExpr

def assertion (ds : Decls) (stmt : Op) : Option Unit := do
  match stmt with
  | .epoch x y =>
    let n ← instant ds x
    let other ← instant ds y
    guard (n = other)
  | .zoned x y =>
    let n ← instant ds x
    let other ← instant ds y
    guard (n = other)
    let _ ← InstantShift.rendering n
    return ()
  | .shift x sub y expected =>
    let n ← instant ds x
    let a ← amount ds y
    guard ((InstantShift.duration (InstantShift.displacement sub a)).valid)
    match expected with
    | none => guard (InstantShift.run n sub a = .rangeError)
    | some (k,delta) =>
      let other ← instant ds k
      guard (InstantShift.run n sub a = .instant (other + delta))

inductive Executed (ids : Ids) (s : Store) : Op → Store → Prop where
  | epoch : Epoch s.time .instant (ids x) n → Epoch s.time .instant (ids y) n →
      Executed ids s (.epoch x y) s
  | zoned : ZonedText s (ids x) n text m → ZonedText m (ids y) n text t →
      Executed ids s (.zoned x y) t
  | range : Shifted s (ids x) (ids y) n sub a .rangeError t →
      Executed ids s (.shift x sub y none) t
  | shifted : Shifted s (ids x) (ids y) n sub a (.instant (other + delta)) t →
      Epoch t.time .instant (ids k) other →
      Executed ids s (.shift x sub y (some (k,delta))) t

theorem unchanged (s : Store) : Extends s s :=
  ⟨⟨rfl,fun _ _ h => ⟨h,rfl⟩⟩,⟨rfl,fun _ _ h => ⟨h,rfl⟩⟩⟩

theorem guarded {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  cases (inferInstance : Decidable p) with
  | isTrue b => exact b
  | isFalse b =>
    unfold guard at h
    rw [ite_eq_right b] at h
    cases h

theorem each {s ds ids o} (live : Active s) (env : Bindings s ds ids)
    {u} (ok : assertion ds o = some u) : ∃ t, Executed ids s o t ∧ Extends s t := by
  cases o with
  | epoch x y =>
    obtain ⟨n,fst,h⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨m,snd,eq⟩ := Assign.bind_some_iff.mp h
    cases guarded eq
    exact ⟨s,.epoch (read live (env.instantAt fst)) (read live (env.instantAt snd)),unchanged s⟩
  | zoned x y =>
    obtain ⟨n,fst,h⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨m,snd,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,eq,cont⟩ := Assign.bind_some_iff.mp h
    cases guarded eq
    obtain ⟨txt,rendered,_⟩ := Assign.bind_some_iff.mp cont
    obtain ⟨v,left⟩ := zonedText live (env.instantAt fst) rendered
    obtain ⟨t,right⟩ := zonedText (live.keep left.preserves)
      ((env.keep left.preserves).instantAt snd) rendered
    exact ⟨t,.zoned left right,left.preserves.trans right.preserves⟩
  | shift x sub y expected =>
    obtain ⟨n,fst,h⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨a,snd,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,valid,h⟩ := Assign.bind_some_iff.mp h
    cases expected with
    | none =>
      obtain ⟨t,r⟩ := shifted live (env.instantAt fst) (env.amountAt snd) (sub:=sub)
        (guarded valid) (guarded h)
      exact ⟨t,.range r,r.preserves⟩
    | some pair =>
      obtain ⟨k,d⟩ := pair
      obtain ⟨m,other,ok⟩ := Assign.bind_some_iff.mp h
      obtain ⟨t,r⟩ := shifted live (env.instantAt fst) (env.amountAt snd) (sub:=sub)
        (guarded valid) (guarded ok)
      exact ⟨t,.shifted r (read (live.keep r.preserves)
        ((env.keep r.preserves).instantAt other)),r.preserves⟩

end JsProof.Test262.DateInstantEdge
