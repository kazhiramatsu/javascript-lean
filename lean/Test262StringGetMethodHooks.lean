import Test262StringGetMethodRequest

/-! A nullish own hook continues to the fallback. All other admitted
hook values raise TypeError before the pattern is converted. Ordinary
conversion performs the separate @@toPrimitive and toString reads. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringGetMethod
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method)
open SpeciesMeta (Family World root base fnProto symbol sees seen)
open PrimitiveHome (key)
open Symbols (Constant)
open Values (Text Datum Number)
open Objects.Strings

variable {f : Maker} {h : World} {v : Objects.Value}

theorem fetched (b : Bound f h v) (s : Text) (arg : Objects.Value) :
    let i := fresh h
    let t := created f h v
    Protocol.getV (ops f i) t (Request f i s arg) = some (.normal v,t) := by
  dsimp only
  change readValue _ _ (Protocol.key (ops f (fresh h)) (Request f (fresh h) s arg)) = _
  rw [computed]
  exact (lookup b.read).1

theorem direct {out} {s : Text} {arg : Objects.Value}
    (ok : Protocol.Fetched (ops f (fresh h)) (Request f (fresh h) s arg) (created f h v) out)
    (ed : Protocol.Edition) :
    Protocol.Executed ed (ops f (fresh h)) (Request f (fresh h) s arg) (created f h v) out := by
  cases f with | mk m q => cases m <;> cases ed <;> exact ok

theorem missing (b : Bound f h v) (yes : nullish v = true)
    (s : Text) (arg : Objects.Value) (ed : Protocol.Edition) :
    let i := fresh h
    let t := created f h v
    Protocol.Executed ed (ops f i) (Request f i s arg) t (.normal none,t) :=
  direct (.normal (fetched b s arg) (.absent yes)) ed

theorem invalid (b : Bound f h v) (no : nullish v = false)
    (s : Text) (arg : Objects.Value) (ed : Protocol.Edition) :
    let i := fresh h
    let t := created f h v
    Protocol.Executed ed (ops f i) (Request f i s arg) t (.typeError,t) :=
  direct (.normal (fetched b s arg) (.invalid no b.inactive)) ed

def converts (f : Maker) (t : World) (i : ObjectId) :=
  decide (Indexed.read t i (.symbol Constant.toPrimitive.id) = some .undef) &&
    decide (Indexed.read t i Conversion.toStringKey = some (.object (i+1))) &&
    allowed f.query

theorem converted {t : World} {i : ObjectId} (ok : converts f t i = true) :
    let lib := (ops f i).strings
    Coerced lib t (.object i) .string lib.codec.asText (.normal f.query,t) := by
  obtain ⟨both,small⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sym,funKey⟩ := Bool.and_eq_true_iff.mp both
  dsimp only
  refine .value (x := text f.query) (t := t) ?_ ?_
  · apply Conversion.Exotic.FromObject.fallback (method := .undef) (t := t)
    · exact (lookup (of_decide_eq_true sym)).1
    · rfl
    · apply Conversion.Ordinary.immediate
      refine .called (t := t) (v := .object (i+1)) (out := (.normal (text f.query),t)) ?_ ?_ ?_
      · exact (lookup (of_decide_eq_true funKey)).1
      · exact decide_eq_true rfl
      · exact ite_eq_left ⟨rfl,rfl,rfl⟩
  · change (if allowed f.query then some (Objects.Completion.normal f.query) else none) = _
    rw [ite_eq_left small]

theorem subject (t : World) (i : ObjectId) (small : allowed s = true) :
    toText (ops f i).strings t (text s) = some (.normal s,t) := by
  apply coerce_iff.mpr
  refine .value (x := text s) (t := t) rfl ?_
  change (if allowed s then some (Objects.Completion.normal s) else none) = _
  rw [ite_eq_left small]

end JsProof.Test262.StringGetMethod
