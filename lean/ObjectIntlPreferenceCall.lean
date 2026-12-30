import ObjectIntlPreferenceRecord
import ObjectIntlSubclassSetup

/-!
The options object, the input conversion and the created Locale have
separate local heap projections. This projection observes ordinary Locale
allocation, branding and either the inherited getter or toString call.
No aliases between distinct projections are used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Preference
open Values (Text)
open Options (ascii field)
open Subclass (basis Uses uses ctor)
open Temporal.Target (plain)

inductive Site where
  | tag | getter
  deriving Repr, DecidableEq, Lean.ToExpr

def Site.name (k : Field) : Site → String
  | .tag => "toString"
  | .getter => k.name

def Site.method : Site → Bool
  | .tag => false
  | .getter => true

def Site.view (k : Field) (e : Entry) : Site → Value
  | .tag => str e.render
  | .getter => e.get k

def initial (k : Field) (s : Site) :=
  ((basis (s.name k) s.method).heap.allocate {}).2

def ready (k : Field) (s : Site) := Subclass.created (initial k s) 2
def slots := register (fun _ _ => false) 7 .locale

def access (v : Value) : Calls Unit := fun method self args h =>
  if method = 4 ∧ args = [] ∧ initialized slots Service.locale.name self = true then
    (.normal v,h) else (.typeError,h)

def say (v : Value) (k : Field) :=
  enter slots Service.locale.name (.object 7) [] (ready k .tag) fun _ _ h =>
    some (.normal v,h)

def Observed (k : Field) (e : Entry) : Site → Value → Prop
  | .getter,v => Get (access (e.get k)) (ready k .getter) 7 (field k.name) (.object 7) 2
      (.normal v,ready k .getter)
  | .tag,v =>
      Get plain (ready k .tag) 7 (field "toString") (.object 7) 2
        (.normal (.object 4),ready k .tag) ∧
      say (str e.render) k = some (.normal v,ready k .tag)

theorem observed (k : Field) (e : Entry) (s : Site) :
    Observed k e s (s.view k e) := by
  cases s with
  | getter =>
    exact ⟨some ⟨2,.accessor (some 4) none false true⟩,
      .parent (o:={prototype:=some 2}) rfl rfl rfl
        (.own (o:=Subclass.proto k.name true) rfl (Object.own_put _ _ _)),.getter⟩
  | tag =>
    exact ⟨⟨some ⟨2,.data (.object 4) true false true⟩,
      .parent (o:={prototype:=some 2}) rfl rfl rfl
        (.own (o:=Subclass.proto "toString" false) rfl (Object.own_put _ _ _)),.data⟩,rfl⟩

structure Called (f : Features) (k : Field) (s : Site) (tag : Tag) (input : Value)
    (converted : Option Text) (expected : Value) : Prop where
  recognized : f.available k = true
  allocated : Uses .locale (initial k s) 3 2 [str (ascii tag.input),.object 6]
  english : (Language.parts (ascii tag.input)).1 = ascii "en"
  starting : Initial (Language.parts (ascii tag.input)).2 tag.prior
  options : Retrieved k.name input
  branded : initialized slots Service.locale.name (.object 7) = true
  method : Observed k (update f k tag converted) s expected
  result : s.view k (update f k tag converted) = expected

theorem called {f : Features} {k} (on : f.available k = true) (input : Value)
    (converted : Option Text) (tag : Tag) (s : Site) {expected : Value}
    (eq : s.view k (update f k tag converted) = expected) :
    Called f k s tag input converted expected := by
  refine ⟨on,uses _ _ ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩,
    (interpreted tag).1,(interpreted tag).2,retrieved _ _,rfl,?_,eq⟩
  rw [← eq]
  exact observed _ _ _

end JsProof.Objects.Intl.Preference
