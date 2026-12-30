import ObjectIntlNumericAbruptCapture
import ObjectIntlNumericAbruptLocaleText
import ObjectIntlNumericAbruptSerialize

/-!
ECMA-402 §20. BigInt and Number check their primitive receivers before constructing NumberFormat. String comparison first converts both strings. A rejected constructor cannot reach any formatting or comparison continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumericAbrupt
open Locales (text)

inductive Diagnosed : Request → Prop where
  | locale : Message.Interpolated arg → Diagnosed (.locale arg)
  | options : Message.Serialized bag → Diagnosed (.options bag)

theorem diagnosed (r : Request) : Diagnosed r := by
  cases r with
  | locale l => exact .locale (Message.interpolated l)
  | options o => exact .options (Message.serialized o)

def StringStep (s : Values.Text) :=
  ∀ h : Store, Strings.Coerced Options.Range.ops h (text s) .string Options.Range.codec.asText
    (.normal s,h)

inductive Raises (r : Request) : Family → Value → Error → Prop where
  | number : Rejects .number r e → Raises r .number (.primitive (.number x)) e
  | bigint : Rejects .number r e → Raises r .bigint (.primitive (.big x)) e
  | compare : StringStep s → StringStep [] → Rejects .collator r e →
      Raises r .string (text s) e

theorem empty : StringStep [] := fun _ => Options.Range.direct rfl

theorem dispatch {f : Family} {r : Request} (bad : Rejects f.owner r r.error) :
    Raises r f f.receiver r.error := by
  cases f with
  | number => exact .number bad
  | bigint => exact .bigint bad
  | string => exact .compare empty empty bad

def raised (h : Store) (e : Error) : Outcome Unit Value :=
  (.throwValue (identity h),extend h e)

theorem interrupted (r : Request) (h : Store) {A : Type}
    (continuation : Value → Store → Option (Outcome Unit A)) :
    Outcome.bind (raised h r.error) continuation =
      some (.throwValue (identity h),extend h r.error) := rfl

structure Checked (f : Family) (r : Request) (h : Store) (prior : Value) : Prop where
  reference : Rejects f.owner r r.error
  conversion : Diagnosed r
  delegated : Raises r f f.receiver r.error
  comparison : Mirrored h prior r.error
  blocked : ∀ {A : Type} (later : Value → Store → Option (Outcome Unit A)),
    Outcome.bind (raised (extend h r.error) r.error) later =
      some (.throwValue (identity (extend h r.error)),extend (extend h r.error) r.error)

def nextReference (f : Family) (h : Store) (prior : Value) :=
  match f with
  | .bigint => catchWith prior h
  | .number | .string => .undef

inductive Visits (f : Family) : List Request → Store → Value → Prop where
  | endOfRows : Ready h → Visits f [] h prior
  | invoke : Checked f r h prior →
      Visits f rs (extend (extend h r.error) r.error) (nextReference f h prior) →
      Visits f (r::rs) h prior

theorem visit {f : Family} {rows : List Request} (all : Every (fun r => Rejects f.owner r r.error) rows)
    {h : Store} (init : Ready h) (prior : Value) : Visits f rows h prior := by
  induction all generalizing h prior with
  | done => exact .endOfRows init
  | @next r rs bad _ ih =>
    have proof := mirrored init prior r.error
    exact .invoke ⟨bad,diagnosed _,dispatch bad,proof,fun k => interrupted _ _ k⟩
      (ih proof.delegated.keep _)

theorem passed (f : Family) : Visits f (schedule f) base .undef :=
  visit (rejects f) ready _

end JsProof.Objects.Intl.NumericAbrupt
