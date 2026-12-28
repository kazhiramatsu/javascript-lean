import Test262RegExpMatchNative
import Test262RegExpMatchGate

/-! A function expression as @@species creates a fresh prototype and
is a genuine constructor. A getter or ordinary method cannot take this
route. The function's implicit this allocation precedes its explicit
body. Only explicit object returns and abrupt completions are supplied
by the Script profiles. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatch
open Objects
open Values (Text)
open StringScripts (State World getter proto)
open RegExpConstructor (protoKey)
open SpeciesConstructor (ctorKey)
open StringMatchIterator (species)
open RegExpMatchReject (put)

variable {A : Type}

abbrev Callback (A : Type) :=
  A → World → ObjectId → List Objects.Value → Option (Outcome State RegExpMatchAll.Matcher)

def functionObject := proto RegExpIterator.functionPrototype
  [(Assign.lengthKey,.data (.primitive (.number .posZero)) false false true),
   (PrimitiveHome.key "name",.data (.primitive (.text (Assignments.ascii "[Symbol.species]")))
      false false true)]

def closure (h : World) : ObjectId × World :=
  let (fn,t) := h.allocate functionObject
  let (p,u) := t.allocate (proto 0 [(ctorKey,BoxedBrand.link fn)])
  (fn,u.setNode fn (functionObject.put protoKey (.data (.object p) true false false)))

def args (i : ObjectId) (f : Text) := [Objects.Value.object i,.primitive (.text f)]

def custom (fn : ObjectId) (body : A) (eval : Callback A)
    (h : World) (i : ObjectId) (f : Text) := do
  let (.object p,t) ← StringMutation.read h fn protoKey | none
  let (j,u) := t.allocate (proto p)
  eval body u j (args i f)

def Custom (fn : ObjectId) (body : A) (eval : Callback A)
    (h : World) (i : ObjectId) (f : Text) (out : Outcome State RegExpMatchAll.Matcher) :=
  ∃ p t j u, Get getter h fn protoKey (.object fn) 3 (.normal (.object p),t) ∧
    t.allocate (proto p) = (j,u) ∧ t.node j = none ∧ u.node j = some (proto p) ∧
    eval body u j (args i f) = some out

theorem custom_iff {eval : Callback A} :
    custom fn body eval h i f = some out ↔ Custom fn body eval h i f out := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive | symbol => cases rest
    | object p =>
      exact ⟨p,t,_,_,StringMutation.read_iff.mp read,rfl,t.allocate_fresh (proto p),t.node_allocate (proto p),rest⟩
  · rintro ⟨p,t,j,u,get,alloc,_,_,ran⟩
    rw [custom,StringMutation.read_iff.mpr get]
    dsimp only [Bind.bind,Option.bind]
    rw [alloc]
    exact ran

structure Site (A : Type) where
  realm : StringFlags.Realm
  pattern : Option Pattern
  base : ObjectId
  borrowed : Bool
  extra : Option (ObjectId × A) := none

def Site.dispatch (site : Site A) (eval : Callback A) : Construct :=
  fun h c i text =>
    match site.extra with
    | some (fn,body) =>
      if c = fn then custom fn body eval h i text
      else native site.realm.scope site.pattern h c i text
    | none => native site.realm.scope site.pattern h c i text

def Site.ops (site : Site A) (eval : Callback A) :=
  operations site.realm.scope (site.extra.map Prod.fst) (site.dispatch eval)

def Site.lookup (site : Site A) := if site.borrowed then loan else method site.base

def Site.execute (site : Site A) (eval : Callback A) (s : Objects.Value) :=
  if resolve site.realm.heap site.lookup then
    RegExpMatchAll.run (site.ops eval) site.realm.heap (.object site.base) s
  else none

def Site.Executed (site : Site A) (eval : Callback A) (s : Objects.Value)
    (out : Outcome State RegExpMatchAll.Result) :=
  Resolved site.realm.heap site.lookup ∧
    RegExpMatchAll.Applied (site.ops eval) site.realm.heap (.object site.base) s out

theorem Site.executed {site : Site A} (ok : site.execute eval s = some out) :
    site.Executed eval s out := by
  unfold execute at ok
  split at ok
  next yes => exact ⟨resolved yes,RegExpMatchAll.run_iff.mp ok⟩
  next => cases ok

def regular (p : Pattern) (r : StringFlags.Realm) : Site A :=
  ⟨r,some p,literalId,false,none⟩

def withFunction (p : Pattern) (r : StringFlags.Realm) (b : A) : Option (Site A) := do
  let (i,t) := r.heap.allocate (proto 0)
  if resolve t RegExpMatchReject.speciesKey then
    let (fn,u) := closure t
    let h := u.setNode i (proto 0 [(species,.fresh (.object fn))])
    let w ← put h literalId ctorKey (.object i)
    return ⟨{r with heap := w},some p,literalId,false,some (fn,b)⟩
  none

theorem function_installed {b : A} (ok : withFunction p r b = some site) :
    ∃ i t fn u, r.heap.allocate (proto 0) = (i,t) ∧
      Resolved t RegExpMatchReject.speciesKey ∧ closure t = (fn,u) ∧
      Objects.Set getter (u.setNode i (proto 0 [(species,.fresh (.object fn))]))
        literalId ctorKey (.object i) (.object literalId) 3 (.normal true,site.realm.heap) ∧
      site.extra = some (fn,b) := by
  unfold withFunction at ok
  split at ok
  next i t alloc =>
    split at ok
    next yes =>
      split at ok
      next fn u fnEq =>
        obtain ⟨w,wrote,rest⟩ := Assign.bind_some_iff.mp ok
        cases rest
        exact ⟨i,t,fn,u,alloc,resolved yes,fnEq,RegExpMatchReject.written wrote,rfl⟩
    next => cases ok

end JsProof.Test262.RegExpMatch
