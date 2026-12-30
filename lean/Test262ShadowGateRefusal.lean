import Test262ShadowGateEffects

/-!
ValidateShadowRealmObject is checked even on calls made with an explicit
receiver. An otherwise callable export-name conversion hook is never
entered. Non-string source arguments are projected to their tags after
evaluation, so no reads from an array, box or conversion object occur.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowGate
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (Site V num str fresh initial realm construct validate)

def InvalidReceiver (m : Method) (x y : V) :=
  let t := (host.allocate {prototype := some 0}).2
  marked t specifier = false ∧
  ∀ ops, Checked marked ops t specifier x y m false (.typeError,t)

theorem invalid (m : Method) (x y : V) : InvalidReceiver m x y :=
  ⟨rfl,fun _ => .invalid rfl⟩

def exportObject : Object :=
  {prototype := some 0,properties := [(Conversion.toStringKey,.fresh (.object (spec+1)))]}
def exportStore := provision (host.allocate exportObject).2 ⟨.string,true⟩

def ExportName (want : Nat) :=
  (∃ f, method exportStore (.object f) = some ⟨.string,true⟩ ∧
    Get unused exportStore spec Conversion.toStringKey specifier 1 (.normal (.object f),exportStore)) ∧
  Checked marked hooks exportStore receiver (str "") specifier .importValue false
    (.typeError,exportStore) ∧
  exportStore.extra.events = [] ∧ exportStore.extra.count = want

theorem export_iff : ExportName want ↔ want = 0 := by
  exact ⟨fun ok => ok.2.2.2.symm,by
    rintro rfl
    exact ⟨⟨spec+1,rfl,get_iff.mpr rfl⟩,.key (s:=[]) rfl (Strings.coerce_iff.mp rfl) rfl,rfl,rfl⟩⟩

def badValues (base : Nat) : List V :=
  [.object base,.object (base+1),num 1,.primitive .null,.undef,.primitive (.flag true),
    .primitive (.flag false),.object (base+2)]

inductive Refused (h : Store) (ops : Strings.Ops Meter) : List V → Nat → Prop where
  | done : Refused h ops [] 0
  | step : Checked marked ops h receiver v .undef .evaluate false (.typeError,h) →
      Refused h ops xs n → Refused h ops (v::xs) (n+1)

theorem Refused.count (all : Refused h ops vs n) : n = vs.length := by
  induction all with
  | done => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

theorem non_strings (h : Store) (ok : marked h receiver = true) (ops : Strings.Ops Meter)
    (base : Nat) : Refused h ops (badValues base) 8 :=
  .step (.source ok rfl) (.step (.source ok rfl) (.step (.source ok rfl)
    (.step (.source ok rfl) (.step (.source ok rfl) (.step (.source ok rfl)
      (.step (.source ok rfl) (.step (.source ok rfl) .done)))))))

theorem inherited (m : Method) (call : Calls (List ObjectId)) :
    Get call initial fresh (varKey m.name) receiver 2 (.normal (.object m.site.id),initial) := by
  cases m <;> exact get_iff.mpr rfl

def NotConstructor (m : Method) (expect : Bool) :=
  m.site.callable = true ∧ m.site.constructible = false ∧
  GlobalConstructor.helper m.site.constructible = some expect ∧
  (∀ call, Get call initial fresh (varKey m.name) receiver 2 (.normal (.object m.site.id),initial)) ∧
  (∀ (h : Store) r x y ops, check marked ops h m true r x y = some (.typeError,h))

theorem not_constructor_iff : NotConstructor m expect ↔ expect = false := by
  have bad := (rejected_new m hooks marked host .undef .undef .undef).1
  have reflects := (GlobalConstructor.reflects _).trans (congrArg some bad)
  exact ⟨fun ok => Option.some.inj (ok.2.2.1.symm.trans reflects),by
    rintro rfl
    exact ⟨by cases m <;> rfl,bad,reflects,inherited m,
      fun h r x y ops => (rejected_new m ops marked h r x y).2⟩⟩

end JsProof.Test262.ShadowGate
