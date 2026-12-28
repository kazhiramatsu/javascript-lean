import ObjectCopyData

/-!
Function.prototype.toString and property keys for ordinary callable
objects with the pristine conversion methods. The host supplies its
source-availability decision and a stable representation when source
text is unavailable. The results hold for every fallback string, hence
also for the subset meeting ECMAScript's NativeFunction grammar.

Assigning a name to an anonymous function does not change its original
source text. Whether the two declarations collide depends on the
strings used for the keys, even when the functions have distinct IDs.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.CallableKeys
open Values (Text)

structure Host where
  source : ObjectId → Option Text
  available : ObjectId → Bool
  fallback : ObjectId → Text

def Host.render (host : Host) (i : ObjectId) : Text :=
  match host.source i with
  | some s => if host.available i then s else host.fallback i
  | none => host.fallback i

def Host.key (host : Host) (i : ObjectId) : Key := .string (host.render i)

inductive Converted (host : Host) (i : ObjectId) : Key → Prop where
  | visible {s} : host.source i = some s → host.available i = true → Converted host i (.string s)
  | hidden {s} : host.source i = some s → host.available i = false →
      Converted host i (.string (host.fallback i))
  | unavailable : host.source i = none → Converted host i (.string (host.fallback i))

variable {host : Host} {i j : ObjectId} {s u : Text} {k a b : Key} {x y : Value}

theorem converted (host : Host) (i : ObjectId) : Converted host i (host.key i) := by
  unfold Host.key Host.render
  cases src : host.source i with
  | none => exact .unavailable src
  | some s =>
    cases showText : host.available i with
    | false => exact .hidden src showText
    | true => exact .visible src showText

theorem Converted.iff : Converted host i k ↔ host.key i = k := by
  constructor
  · intro h
    unfold Host.key Host.render
    cases h with
    | visible src yes => rw [src,yes]; rfl
    | hidden src no => rw [src,no]; rfl
    | unavailable src => rw [src]
  · intro same
    rw [← same]
    exact converted host i

theorem visible_iff (a : host.source i = some s) (b : host.source j = some u)
    (first : host.available i = true) (second : host.available j = true) :
    host.key i = host.key j ↔ s = u := by
  rw [Converted.iff.mp (.visible a first),Converted.iff.mp (.visible b second)]
  exact ⟨Key.string.inj,congrArg _⟩

theorem hidden_iff (a : host.source i = some s) (b : host.source j = some u)
    (first : host.available i = false) (second : host.available j = false) :
    host.key i = host.key j ↔ host.fallback i = host.fallback j := by
  rw [Converted.iff.mp (.hidden a first),Converted.iff.mp (.hidden b second)]
  exact ⟨Key.string.inj,congrArg _⟩

def first (proto : Option ObjectId) (a : Key) (x : Value) : Object :=
  ({ prototype := proto } : Object).put a (.fresh x)

def pair (proto : Option ObjectId) (a b : Key) (x y : Value) : Object :=
  (first proto a x).put b (.fresh y)

theorem one (proto : Option ObjectId) (a : Key) (x y : Value) :
    (pair proto a a x y).creationOrder = [a] := by
  rw [pair,Object.creationOrder_put,first,Object.own_put]
  rfl

theorem two (proto : Option ObjectId) (ne : a ≠ b) (x y : Value) :
    (pair proto a b x y).creationOrder = [a,b] := by
  rw [pair,Object.creationOrder_put,first,Object.own_put_other _ (Ne.symm ne)]
  rfl

theorem collision_iff (proto : Option ObjectId) (a b : Key) (x y : Value) :
    (pair proto a b x y).creationOrder.length = 1 ↔ a = b := by
  by_cases eq : a = b
  · rw [eq,one]; exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rw [two proto eq]
    exact ⟨fun h => (by cases h),fun h => False.elim (eq h)⟩

theorem first_read (proto : Option ObjectId) (a b : Key) (x y : Value) :
    (pair proto a b x y).own a = some (.fresh (if a = b then y else x)) := by
  by_cases eq : a = b
  · rw [ite_eq_left eq,eq,pair,Object.own_put]
  · rw [ite_eq_right eq,pair,Object.own_put_other _ eq,first,Object.own_put]

end JsProof.Objects.CallableKeys
