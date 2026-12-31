import Test262FunctionRestNamesArray

/-! The certificate checks the inherited method identities as well as the absence of Symbol.toPrimitive. Only after valueOf returns the receiver does toString call the observed join. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def atKey (h : Store) (k : Key) (v : V) :=
  decide (FunctionSurface.read h 2 k = some v)

def path (h : Store) :=
  atKey h (.symbol sym) .undef && (atKey h Conversion.valueOfKey (.object 3) &&
    (atKey h Conversion.toStringKey (.object 4) && atKey h ArrayJoin.joinKey (.object 5)))

theorem found {h k v} (ok : atKey h k v = true) : lookup h 2 k = some (.normal v,h) :=
  get_iff.mp (FunctionSurface.read_get (of_decide_eq_true ok))

def Converted (h t : Store) (s : Text) :=
  (∃ work, ArrayJoin.Executes joining h (.object 2) .undef (.normal s,t) work ∧ work ≤ 8) ∧
  ArrayJoin.Stringifies dispatch h (.object 2) (.normal (.primitive (.text s)),t) ∧
  Conversion.Exotic.Converts operations sym h none (.object 2) (.normal (.primitive (.text s)),t)

theorem converted {h s t} (route : path h = true)
    (ok : join h (.object 2) = some (.normal s,t)) : Converted h t s := by
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp route
  obtain ⟨b,r⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp r
  let out : Outcome Unit V := (.normal (.primitive (.text s)),t)
  have dispatched : ArrayJoin.stringify dispatch h (.object 2) = some out := by
    have select := ArrayJoin.selected (ops:=dispatch) (receiver:=.object 2) (i:=2)
      (t:=h) (h:=h) (f:=.object 5) (u:=h) rfl (found d) rfl
    rw [select]
    change ((join h (.object 2)).map _) = _
    rw [ok]
    rfl
  refine ⟨ArrayJoin.invoke_iff.mp ok,ArrayJoin.stringify_iff.mp dispatched,?_⟩
  apply Conversion.Exotic.FromObject.fallback (method:=.undef) (t:=h) (found a) rfl
  have first : Conversion.Attempts operations h 2 Conversion.valueOfKey (.normal none,h) :=
    .called (v:=.object 3) (t:=h) (out:=(.normal (.object 2),h)) (found b) rfl rfl
  exact Conversion.Ordinary.fallback first
    (.called (v:=.object 4) (t:=h) (out:=out) (found c) rfl dispatched)

end JsProof.Test262.FunctionRestNames
