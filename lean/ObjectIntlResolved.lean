import ObjectIntlRecordRead

/-!
ECMA-402 §12.3.2 Table 18. Resolution preserves the slot order,
skips an absent languageDisplay, and always writes the selected locale
first. The host-chosen locale stays a parameter of the construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Record
open Values (Text)

def display : Results → Option Results
  | [("localeMatcher",_), ("style",style), ("type",kind), ("fallback",fallback),
      ("languageDisplay",languageDisplay)] =>
    let common := [("style",style),("type",kind),("fallback",fallback)]
    if kind = ascii "language" then some (common ++ [("languageDisplay",languageDisplay)])
    else some common
  | _ => none

def localeKey := field "locale"
def ordinary : Object := {prototype:=some 0}

def write : Object → Results → Object
  | o,[] => o
  | o,(k,v)::rest => write (o.put (field k) (.fresh (string v))) rest

def result (locale : Text) (fields : Results) :=
  write (ordinary.put localeKey (.fresh (string locale))) fields

theorem parent_result (locale : Text) (fields : Results) :
    (result locale fields).prototype = some 0 := by
  have keep (o : Object) : (write o fields).prototype = o.prototype := by
    induction fields generalizing o with
    | nil => rfl
    | cons p tail ih =>
      cases p
      rw [write,ih]
      rfl
  exact keep _

def Agrees (o p : Object) := ∀ k, k ≠ localeKey → o.own k = p.own k

theorem Agrees.put {o p : Object} (same : Agrees o p) (k : Key) (d : Descriptor) :
    Agrees (o.put k d) (p.put k d) := by
  intro key other
  by_cases eq : key = k
  · rw [eq,Object.own_put,Object.own_put]
  · rw [Object.own_put_other o eq,Object.own_put_other p eq]
    exact same _ other

theorem Agrees.writeAll {o p : Object} (same : Agrees o p) (rs : Results) :
    Agrees (write o rs) (write p rs) := by
  induction rs generalizing o p with
  | nil => exact same
  | cons row rest ih => cases row; exact ih (same.put _ _)

theorem independent (locale : Text) (fields : Results) :
    Agrees (result locale fields) (write ordinary fields) :=
  Agrees.writeAll (fun _ ne => Object.own_put_other _ ne _) fields

def resolve {S : Type} (brands : Intl.Slots) (slots : ObjectId → Option Results)
    (self : Value) (locale : Text) (h : Heap S) :=
  enter brands Service.display.name self [] h fun i _ t => do
    let fields ← display (← slots i)
    let (j,u) := t.allocate (result locale fields)
    return (.normal j,u)

theorem resolved {S : Type} (h : Heap S) (locale : Text)
    {brands : Intl.Slots} {slots : ObjectId → Option Results} {i xs fields}
    (active : brands i Service.display.name = true)
    (ready : slots i = some xs) (done : display xs = some fields) :
    let o := result locale fields
    let (j,t) := h.allocate o
    resolve brands slots (.object i) locale h = some (.normal j,t) ∧
      h.node j = none ∧ t.node j = some o ∧ o.prototype = some 0 := by
  refine ⟨?_,Heap.allocate_fresh _ (result locale fields),Heap.node_allocate _ _,parent_result _ _⟩
  rw [resolve,Intl.accepts active]
  simp only [ready,Option.bind_eq_bind,Option.bind_some,done]
  rfl

end JsProof.Objects.Intl.Options.Record
