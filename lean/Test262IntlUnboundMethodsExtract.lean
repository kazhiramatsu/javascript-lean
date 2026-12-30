import ObjectIntlEntry
import Test262IntlBrandRealm
import ObjectIntlInstance

/-!
Extraction is an inherited ordinary data read. The service instance
has the correct private slot. The subsequent identifier call supplies
undefined instead of the original receiver, in both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlUnboundMethods
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl (Service)
open IntlBrand (Site r initial live empty)
open ConstructorRealm (instanceObject)
inductive API where
  | duration | durationParts | durationResults | range | rangeParts | plural
  deriving Repr, Lean.ToExpr, DecidableEq

def API.service : API → Service
  | .range | .rangeParts => .number
  | .plural => .plural
  | _ => .duration

def API.name : API → String
  | .duration => "format"
  | .durationParts => "formatToParts"
  | .durationResults => "resolvedOptions"
  | .range => "formatRange"
  | .rangeParts => "formatRangeToParts"
  | .plural => "selectRange"

def API.site (a : API) : Site := ⟨a.service.name,a.name,false,false⟩
def API.frame (a : API) := initial a.site

def silent : Calls Unit := fun _ _ _ h => (.typeError,h)
def ops : ConstructorRealm.Ops Unit :=
  ⟨silent,fun i => if i = r.ctor then some ⟨0,5⟩ else none,11⟩
def tagged := instanceObject r.holder
def API.created (a : API) := (a.frame.allocate tagged).2
def API.slots (a : API) := Intl.register empty 11 a.service

theorem installed (a : API) :
    Intl.Created ops (fun _ => r.holder) a.service .omitted r.ctor a.frame 11 a.created := by
  apply Intl.created
  cases a <;> rfl

theorem inherits (a : API) (call : Calls Unit) :
    Get call a.created 11 (key a.name) (.object 11) 2
      (.normal (.object r.function),a.created) := by
  have parent : a.created.node 11 = some tagged := rfl
  obtain ⟨o,node,hit⟩ := (live a.site).slot
  exact ⟨_,.parent parent rfl rfl (.own (Heap.allocate_preserves node tagged) hit),.data⟩

inductive Args where
  | none
  | pair (left right : Nat)
  | duration (hours minutes seconds : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def durationBag (h m s : Nat) :=
  let o := IntlBrand.plain.put (key "hours") (.fresh (num h))
  (o.put (key "minutes") (.fresh (num m))).put (key "seconds") (.fresh (num s))

def Args.values : Args → List V
  | .none => []
  | .pair x y => [num x,num y]
  | .duration .. => [.object 12]

def Args.after (a : API) : Args → Store
  | .duration h m s => (a.created.allocate (durationBag h m s)).2
  | _ => a.created

theorem argument (f : API) (h m s : Nat) :
    let xs := Args.duration h m s
    f.created.node 12 = none ∧
    (xs.after f).node 12 = some (durationBag h m s) ∧
    (durationBag h m s).own (key "hours") = some (.fresh (num h)) ∧
    (durationBag h m s).own (key "minutes") = some (.fresh (num m)) ∧
    (durationBag h m s).own (key "seconds") = some (.fresh (num s)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Extracted (f : API) (xs : Args) : Prop where
  listed : f.site.Listed
  resolved : IntlBrand.Live r f.site f.frame
  issued : Intl.Created ops (fun _ => r.holder) f.service .omitted r.ctor f.frame 11 f.created
  inherited : ∀ call, Get call f.created 11 (key f.name) (.object 11) 2
    (.normal (.object r.function),f.created)
  argument : ∀ h m s, xs = .duration h m s →
    f.created.node 12 = none ∧
    (xs.after f).node 12 = some (durationBag h m s) ∧
    (durationBag h m s).own (key "hours") = some (.fresh (num h)) ∧
    (durationBag h m s).own (key "minutes") = some (.fresh (num m)) ∧
    (durationBag h m s).own (key "seconds") = some (.fresh (num s))
  callable : IntrinsicType.typeOf r.calls (.object r.function) = str "function"
  branded : ∀ A (k : Intl.Entry.After Unit A),
    Intl.enter f.slots f.service.name (.object 11) xs.values (xs.after f) k =
      k 11 xs.values (xs.after f)
  rejects : Intl.Rejects f.slots f.service.name .undef xs.values (xs.after f)
  before : ∀ m : Intl.Endpoints.Method, m.service = f.service → m.name = f.name →
    ∀ (conv : Strings.Ops Unit) (p : ObjectId),
      Intl.Endpoints.run m f.slots conv p (xs.after f) .undef xs.values =
        some (.typeError,xs.after f)

theorem extracted {f : API} (found : f.site.admitted = true) (xs : Args) :
    Extracted f xs :=
  ⟨IntlBrand.listed found,live _,installed _,inherits _,fun h m s eq => eq.symm ▸ argument f h m s,rfl,
    fun _ k => Intl.accepts ((installed f).branded empty) k,Intl.reject rfl,
    fun _ _ _ conv p => Intl.Endpoints.before rfl conv p _ _⟩
end JsProof.Test262.IntlUnboundMethods
