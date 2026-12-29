import Test262TypedLocaleRead

/-!
The heading prototype and the local conversion heap are independent
of the typed byte store. Every invoked user hook ignores its arguments.
Receiver order records the primitive passed by Invoke. A returning hook
may allocate a fresh object. Only the coercion hook increments the
counter for object returns. No closed-form first-error rule is assumed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

inductive Action where
  | fail (later : Bool)
  | tag
  deriving Repr, Lean.ToExpr, DecidableEq

structure Hook where
  family : Family
  site : Site
  action : Action
  deriving Repr, Lean.ToExpr

structure Effect where
  calls : Nat := 0
  seen : List V := []
  atSite : List Site := []
  error : Option ObjectId := none
  unexpected : Bool := false

abbrev Memory := Heap Effect

def idMethod := 3
def idString := 4
def idFallback := 5
def idUnused := 6
def idError := 7
def idNumeric := 8
def idBig := 9

def methodKey := key "toLocaleString"
def primitive (p : Hook) (f : Family) : Object :=
  let base : Object := {prototype:=some 0}
  if p.family = f then base.put methodKey (.data (.object idMethod) true false true) else base

def initial (p : Hook) : Memory :=
  ⟨[TypedRange.root,{}, {}, {}, {}, {}, {}, {prototype:=some 0},
     primitive p .numeric,primitive p .big],{}⟩

def errorObject : Object := {prototype:=some idError}

def fail (h : Memory) : Outcome Effect V :=
  let (id,t) := h.allocate errorObject
  (.throwValue (.object id),{t with extra:={h.extra with error:=some id}})

def bad (h : Memory) : Outcome Effect V :=
  (.typeError,{h with extra:={h.extra with unexpected:=true}})

def act (p : Hook) (site : Site) (h : Memory) : Outcome Effect V :=
  let n := h.extra.calls + 1
  let t := {h with extra:={h.extra with calls:=n,atSite:=h.extra.atSite ++ [site]}}
  match p.action with
  | .fail later => if later ∧ n ≤ 1 then (.normal .undef,t) else fail t
  | .tag =>
    match NumberText.render (.ofNat n) with
    | none => bad t
    | some suffix => (.normal (.primitive (.text (ascii "hacks" ++ suffix))),t)

def returned (p : Hook) : Object :=
  let o : Object := {prototype:=some 0}
  if p.site = .fallback then
    (o.put toStringKey (.fresh .undef)).put valueOfKey (.fresh (.object idFallback))
  else
    let t := o.put toStringKey (.fresh (.object idString))
    if p.action = .tag then t.put valueOfKey (.fresh (.object idUnused)) else t

def invoke (p : Hook) (h : Memory) (v : V) : Outcome Effect V :=
  let t := {h with extra:={h.extra with seen:=h.extra.seen ++ [v]}}
  if p.site = .direct then act p .direct t else
    let (id,u) := t.allocate (returned p)
    (.normal (.object id),u)

def call (p : Hook) : Calls Effect := fun fn self args h =>
  if fn = idMethod then invoke p h self
  else if args ≠ [] then bad h
  else if fn = idString then act p .text h
  else if fn = idFallback then act p .fallback h
  else if fn = idUnused then fail h
  else if fn = 1 then (.normal self,h)
  else if fn = 2 then (.normal (str "[object Object]"),h)
  else bad h

def conversion (p : Hook) : Conversion.Operations Effect where
  get h i k := get (call p) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 1 ∨ v = .object 2 ∨ v = .object idString ∨
    v = .object idFallback ∨ v = .object idUnused)
  call h v self args := do
    let .object i := v | none
    return call p i self args h

def home : V → Option ObjectId
  | .primitive (.number _) => some idNumeric
  | .primitive (.big _) => some idBig
  | _ => none

def dispatch (p : Hook) (h : Memory) (v : V) (args : List V) : Option (Outcome Effect V) := do
  let i ← home v
  let got ← Objects.get (call p) h i methodKey v h.nodes.length
  got.bind fun fn t =>
    if fn = .object idMethod then some (call p idMethod v args t) else some (.typeError,t)

def render (p : Hook) := Strings.toText (TypedJoin.strings (conversion p))

def ops (p : Hook) (a : Snapshot) : TypedArrays.Locale.Ops Effect :=
  ⟨TypedJoin.base a,dispatch p,render p⟩

def piece (p : Hook) (h : Memory) (d : Datum) :=
  Outcome.after (dispatch p h (.primitive d) []) fun x t => render p t x

theorem ignores (p : Hook) (h : Memory) (v : V) (args : List V) :
    dispatch p h v args = dispatch p h v [] := by
  unfold dispatch
  cases home v with
  | none => rfl
  | some i =>
    dsimp only [Option.bind,Bind.bind]
    cases Objects.get (call p) h i methodKey v h.nodes.length with
    | none => rfl
    | some got =>
      obtain ⟨done,t⟩ := got
      cases done <;> rfl

theorem element {d : Datum} (numeric : d ≠ .undef ∧ d ≠ .null)
    (p : Hook) (a : Snapshot) (h : Memory) (args : List V) :
    ArrayJoin.element ((ops p a).adapt args) h (.primitive d) = piece p h d := by
  have plain : ArrayJoin.element ((ops p a).adapt args) h (.primitive d) =
      Outcome.after (dispatch p h (.primitive d) args) (fun x t => render p t x) := by
    cases d with
    | undef => exact False.elim (numeric.1 rfl)
    | null => exact False.elim (numeric.2 rfl)
    | _ => rfl
  rw [plain,ignores];rfl

def standard : Entry := ⟨28,.prototype,"toLocaleString",0,.validate⟩

theorem lookup (l : Layout) (cap : TypedArrays.Capacity) :
    Lookup "toLocaleString" standard l cap := by
  have found : resolve .prototype "toLocaleString" = some standard := rfl
  exact ⟨(TypedArrayStates.inherited_method found l cap []).1,
    fun xs => (TypedArrayStates.inherited_method found l cap xs).2⟩
end JsProof.Test262.TypedLocale
