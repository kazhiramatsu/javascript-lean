import Test262ClassShapeScope

/-!
Get and Set retain the receiver even when the method lives on its
prototype. Unregistered calls or unbound setter slots cannot discharge
normal completion. The admitted code never calls a generator body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ClassStatic (blank)
open Classes.Restricted (RestrictedKey)

def Scope.find (s : Scope) (id : ObjectId) :=
  s.functions.find? (fun entry => decide (entry.id = id))

def execute (body : Code) (args : List V) (h : World) : Outcome State V :=
  match body,args with
  | .give n,[] => (.normal (num n),h)
  | .store x,[v] =>
    if (ObjectBox.lookup h x).isSome then (.normal .undef,put h x v)
    else (.throwValue .undef,h)
  | .empty,_ => (.normal .undef,h)
  | _,_ => (.throwValue .undef,h)

def Scope.calls (s : Scope) : Objects.Calls State := fun fn _ args h =>
  match s.find fn with
  | none => (.throwValue .undef,h)
  | some entry =>
    if entry.kind = .generator then (.throwValue .undef,h)
    else execute entry.code args h

def Scope.read (s : Scope) (h : World) (id : ObjectId) (k : Key) : Option (V × World) := do
  let (.normal v,t) ← get s.calls h id k (.object id) h.nodes.length | none
  return (v,t)

def Access (s : Scope) (h : World) (id : ObjectId) (k : Key) (v : V) (t : World) :=
  Get s.calls h id k (.object id) h.nodes.length (.normal v,t)

def Scope.invoke (s : Scope) (h : World) (id : ObjectId) (k : Key) : Option (V × World) := do
  let (.object fn,t) ← s.read h id k | none
  let (.normal v,u) := s.calls fn (.object id) [] t | none
  return (v,u)

def Invoked (s : Scope) (h : World) (id : ObjectId) (k : Key) (v : V) (t : World) :=
  ∃ fn u, Access s h id k (.object fn) u ∧ s.calls fn (.object id) [] u = (.normal v,t)

def Scope.getter (s : Scope) (h : World) (id : ObjectId) (k : Key) (invoke : Bool) :=
  if invoke then s.invoke h id k else s.read h id k

def Reads (s : Scope) (h : World) (id : ObjectId) (k : Key) (invoke : Bool) (v : V) (t : World) :=
  if invoke then Invoked s h id k v t else Access s h id k v t

def Scope.applySetter (s : Scope) (h : World) (id : ObjectId) (k : Key) (v : V) :
    Option World := do
  let some ⟨_,.accessor _ (some setter) _ _⟩ ← search h id k h.nodes.length | none
  let (.normal _,t) := s.calls setter (.object id) [v] h | none
  return t

def Assigned (s : Scope) (h : World) (id : ObjectId) (k : Key) (v : V) (t : World) :=
  ∃ home g fn e c ret, Search h id k h.nodes.length (some ⟨home,.accessor g (some fn) e c⟩) ∧
    s.calls fn (.object id) [v] h = (.normal ret,t)

variable {s : Scope} {h t : World} {k : Key} {v : V} {id : ObjectId}

theorem read_iff : s.read h id k = some (v,t) ↔ Access s h id k v t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,found,done⟩ := unpack ok
    cases tag <;> cases done
    exact get_iff.mpr found
  · intro ok
    exact repack (get_iff.mp ok) rfl

theorem invoke_iff : s.invoke h id k = some (v,t) ↔ Invoked s h id k v t := by
  constructor
  · intro ok
    obtain ⟨⟨obj,u⟩,fn,done⟩ := unpack ok
    cases obj with
    | object i =>
      cases hit : s.calls i (.object id) [] u with
      | mk tag w =>
        dsimp only at done
        rw [hit] at done
        cases tag <;> cases done
        exact ⟨_,_,read_iff.mp fn,hit⟩
    | _ => cases done
  · rintro ⟨_,_,read,call⟩
    refine repack (read_iff.mpr read) ?_
    dsimp only
    rw [call]; rfl

theorem reads_iff {invoke : Bool} :
    s.getter h id k invoke = some (v,t) ↔ Reads s h id k invoke v t := by
  cases invoke with
  | true => exact invoke_iff
  | false => exact read_iff

theorem setter_iff : s.applySetter h id k v = some t ↔ Assigned s h id k v t := by
  constructor
  · intro ok
    obtain ⟨found,hit,done⟩ := unpack ok
    cases found with
    | none => cases done
    | some f =>
      cases f with
      | mk home d =>
        cases d with
        | data => cases done
        | accessor g setter e c =>
          cases setter with
          | none => cases done
          | some i =>
            cases called : s.calls i (.object id) [v] h with
            | mk tag u =>
              dsimp only at done
              rw [called] at done
              cases tag <;> cases done
              exact ⟨_,_,_,_,_,_,search_iff.mpr hit,called⟩
  · rintro ⟨_,_,_,_,_,_,found,call⟩
    refine repack (search_iff.mp found) ?_
    dsimp only
    rw [call];rfl

theorem Assigned.set (ok : Assigned s h id k v t) :
    Objects.Set s.calls h id k v (.object id) h.nodes.length (.normal true,t) := by
  obtain ⟨_,g,fn,e,c,_,hit,call⟩ := ok
  have writes := Write.setter (call := s.calls) (h := h) (k := k) (v := v)
    (this := .object id) (s := fn) (g := g) (e := e) (c := c)
  rw [call] at writes
  exact ⟨_,hit,writes⟩

theorem Assigned.effect (ok : Assigned s h id k v t) :
    t = h ∨ ∃ x, (ObjectBox.lookup h x).isSome = true ∧ t = put h x v := by
  obtain ⟨_,_,fn,_,_,_,_,call⟩ := ok
  unfold Scope.calls at call
  cases entry : s.find fn with
  | none => rw [entry] at call;cases call
  | some f =>
    rw [entry] at call
    dsimp only at call
    split at call
    · cases call
    · cases code : f.code with
      | empty => rw [code] at call;cases call;exact .inl rfl
      | give => rw [code] at call;cases call
      | store x =>
        rw [code,execute] at call
        split at call
        · next valid => cases call;exact .inr ⟨x,valid,rfl⟩
        · cases call
end JsProof.Test262.ClassShape
