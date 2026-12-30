import ObjectIntlRecord

/-!
ECMA-402 §§12, 14 and 19. ResolveOptions and all following
string-valued constructor option reads. Undefined DisplayNames.type
cannot complete initialization. The constructor still reads and
validates languageDisplay for every type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Record
open Values (Text)

abbrev Results := List (String × Text)

def run (s : Service) (b : Bag) : List String → Option Results
  | [] => some []
  | k::rest => do
    let t ← decode s k (read b k)
    return (k,t)::(← run s b rest)

inductive Reads (s : Service) (b : Bag) : List String → Results → Prop where
  | done : Reads s b [] []
  | step : Get Coercion.reject (initial b) 1 (field k) (.object 1) 2 (.normal v,initial b) →
      Applied b s k v t → Reads s b ks ts → Reads s b (k::ks) ((k,t)::ts)

theorem reads {s b ks results} (ok : run s b ks = some results) : Reads s b ks results := by
  induction ks generalizing results with
  | nil => cases ok; exact .done
  | cons k ks ih =>
    rw [run] at ok
    obtain ⟨t,got,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ts,rest,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .step (fetched b k _) (decoded _ got) (ih rest)

def supported : Service → Bool
  | .display | .segmenter | .list => true
  | _ => false

def collect (s : Service) (b : Bag) : Option Results := do
  guard (supported s)
  run s b (names s)

structure Initialized (s : Service) (b : Bag) (out : Results) : Prop where
  service : supported s = true
  prepared : ∀ box, (Site.mk s false).prepare box (initial b) (.object 1) =
    some ⟨.normal 1,initial b,[]⟩
  trace : Reads s b (names s) out

theorem initialized {s b r} (ok : collect s b = some r) :
    Initialized s b r := by
  have valid : supported s = true := by
    cases good : supported s with
    | false => rw [collect,good] at ok; cases ok
    | true => rfl
  rw [collect,valid] at ok
  exact ⟨valid,fun _ => rfl,reads ok⟩

def accepts (s : Service) (b : Bag) := (collect s b).isSome
theorem accepted {s b} (ok : accepts s b = true) : ∃ r, Initialized s b r := by
  unfold accepts at ok
  cases e : collect s b with
  | none => rw [e] at ok; cases ok
  | some r => exact ⟨r,initialized e⟩

def missingType (b : Bag) :=
  let s := Service.display
  (run s b ["localeMatcher","style"]).isSome && decide (read b "type" = .undef)

theorem missing {b} (ok : missingType b = true) :
    ∃ rs, Reads .display b ["localeMatcher","style"] rs ∧
      Get Coercion.reject (initial b) 1 (field "type") (.object 1) 2 (.normal .undef,initial b) ∧
      fallback .display "type" = none ∧ collect .display b = none := by
  rw [missingType,Bool.and_eq_true,decide_eq_true_eq] at ok
  have atType := fetched b "type" Coercion.reject
  rw [ok.2] at atType
  cases e : run .display b ["localeMatcher","style"] with
  | none => rw [e] at ok; cases ok.1
  | some rs =>
    refine ⟨rs,reads e,atType,rfl,?_⟩
    change run .display b ["localeMatcher","style","type","fallback","languageDisplay"] = none
    rw [run,run,run,ok.2]
    cases decode .display "localeMatcher" (read b "localeMatcher") <;>
      cases decode .display "style" (read b "style") <;> rfl

end JsProof.Objects.Intl.Options.Record
