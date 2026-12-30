import ObjectGlobalBinding
import Test262DirectiveRead

/-!
Global Script lexical bindings. Object extensibility is irrelevant. Check lexical collisions and restricted own globals before creating an uninitialized cell. Distinguish write failure from a parser refusal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalLayer
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)

abbrev V := Objects.Value

def restricted (o : Object) (k : Key) : Bool :=
  match o.own k with
  | none => false
  | some d => !d.configurable

theorem allowed {o : Object} {k : Key} : restricted o k = false ↔
    ∀ d, o.own k = some d → d.configurable = true := by
  unfold restricted
  cases h : o.own k with
  | none =>
    constructor
    · intro _ d eq;cases eq
    · intro _;rfl
  | some d =>
    constructor
    · intro ok v eq;cases eq; exact Bool.not_eq_false' _ |>.mp ok
    · intro yes; exact Bool.not_eq_false' _ |>.mpr (yes d rfl)

def room (e : Env) (k : Key) := (find k e.locals).isNone && !restricted e.target k
def pending (e : Env) (k : Key) (w : Bool) := e.push k ⟨none,w⟩
def installed (e : Env) (k : Key) (w : Bool) (v : V) := e.push k ⟨some v,w⟩

def reserve (strict : Bool) (e : Env) (k : Key) (w : Bool) : Option Env :=
  if room e k then
    e.declare (.script strict) k (if w then .mutable else .constant)
  else none

theorem ready (e : Env) (k : Key) :
    room e k = true ↔ find k e.locals = none ∧
      ∀ d, e.target.own k = some d → d.configurable = true := by
  rw [← allowed,room,Bool.and_eq_true,Bool.not_eq_true']
  cases find k e.locals with
  | none => exact ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨rfl,h.2⟩⟩
  | some c =>
    constructor
    · intro h;cases h.1
    · intro h;cases h.1

theorem reserve_iff {e t : Env} {k : Key} {w strict : Bool} :
    reserve strict e k w = some t ↔ room e k = true ∧ t = pending e k w := by
  unfold reserve
  cases eq : room e k with
  | false =>
    constructor
    · intro h;cases h
    · intro h;cases h.1
  | true =>
    have missing := ((ready e k).mp eq).1
    rw [ite_eq_left rfl]
    unfold Env.declare
    rw [missing]
    cases w <;> constructor <;> intro h
    · cases h;exact ⟨rfl,rfl⟩
    · rw [h.2];rfl
    · cases h;exact ⟨rfl,rfl⟩
    · rw [h.2];rfl

theorem started {e t k w strict} (ok : reserve strict e k w = some t) (v : V) :
    t.target = e.target ∧ find k t.locals = some ⟨none,w⟩ ∧
    t.read (.script strict) k = none ∧
    t.initialize k v = some (installed t k w v) ∧
    (installed t k w v).read (.script strict) k = some v := by
  rw [(reserve_iff.mp ok).2]
  exact ⟨rfl,TopLevel.find_head ..,TopLevel.read_head ..,
    TopLevel.initialize_head ..,TopLevel.read_head ..⟩

/-- Only non-deletable Script lexicals are represented in the declarative projection.
An immutable binding is strict even in a sloppy caller. -/
def write (strict : Bool) (e : Env) (k : Key) (x : V) : Option (Objects.Completion Unit × Env) :=
  match find k e.locals with
  | some ⟨some _,true⟩ => (e.assign (.script strict) k x).map (fun t => (.normal (),t))
  | some ⟨some _,false⟩ => some (.typeError,e)
  | _ => none

def erase (strict : Bool) (e : Env) (k : Key) : Option (Bool × Env) :=
  if strict then none else (find k e.locals).map (fun _ => (false,e))

theorem replace (strict : Bool) (e : Env) (k : Key) (old v : V) :
    write strict (installed e k true old) k v =
      some (.normal (),installed (installed e k true old) k true v) := by
  unfold write installed Env.push
  rw [TopLevel.find_head]
  exact congrArg (fun (res : Option Env) => res.map (fun t => (Objects.Completion.normal (),t)))
    (TopLevel.assign_head e k (.script strict) old v)

theorem blocked (strict : Bool) (e : Env) (k : Key) (old v : V) :
    write strict (installed e k false old) k v =
      some (.typeError,installed e k false old) := by
  unfold write installed Env.push
  rw [TopLevel.find_head]

theorem cannot_remove (e : Env) (k : Key) (v : V) (w : Bool) :
    let t := installed e k w v
    erase false t k = some (false,t) ∧ t.read (.script false) k = some v ∧
    erase true t k = none := by
  refine ⟨?_,TopLevel.read_head ..,rfl⟩
  unfold erase installed Env.push
  rw [TopLevel.find_head]
  rfl

end JsProof.Test262.GlobalLayer
