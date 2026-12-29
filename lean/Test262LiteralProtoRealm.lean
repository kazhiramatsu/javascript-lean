import Test262LiteralProtoContrast

/-!
Object.defineProperty converts an actual descriptor object before applying it to Object.prototype. The legacy __proto__ accessor already exists and the new setter-only descriptor preserves its getter. Calling the replacement setter would allocate and throw a fresh Test262Error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralProto
open Values (Text)
open Objects (Heap Object Descriptor ObjectId Key)
open GeneratorMeta (num flag key ascii fn unpack repack objectProto functionProto)
open LiteralMethod (Probe Closure Registry fresh own value retrieve)
open Objects.Properties (Fields Applied)
open Objects.Properties (defineProperty toDescriptor Hooks)

inductive Program where
  | readonly (inherited : Nat) (first : Option Nat) (own : Nat) (expected : Option Nat)
  | poison (message : Text)
  | repeated (getter setter expectGet expectSet : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Event where
  | raised (id : ObjectId) (value : Text)
  | method (kind : LiteralMethod.Kind) (id : ObjectId)
  | called (id receiver : ObjectId) (args : List V) (arg result : V)
  deriving Repr, DecidableEq

structure Memory where
  poison : Option (ObjectId × Text) := none
  methods : Registry (Option Nat) := []
  trace : List Event := []

abbrev Store := Heap Memory

def log (h : Store) (ev : Event) : Store :=
  {h with extra := {h.extra with trace := h.extra.trace ++ [ev]}}

def legacyGet := LiteralMethod.baseNodes.length
def legacySet := legacyGet + 1
def errorProto := legacyGet + 2

def initial : Store :=
  let h : Store := {extra := {}, nodes := LiteralMethod.baseNodes ++
    [fn functionProto "get __proto__" 0,fn functionProto "set __proto__" 1,fresh]}
  h.setNode objectProto {properties := [(magic,.accessor (some legacyGet) (some legacySet) false true)]}

def calls : Objects.Calls Memory := fun id _ _ h =>
  match h.extra.poison with
  | some (f,msg) =>
    if id == f then
      let (e,t) := h.allocate {prototype := some errorProto}
      (.throwValue (.object e),log t (.raised f msg))
    else (.typeError,h)
  | none => (.typeError,h)

def hooks : Hooks Memory where
  call := calls
  callable := fun h id => match h.extra.poison with
    | some (f,_) => f == id
    | none => false

def define (h : Store) (k : Key) (obj : Object) : Option Store := do
  let (j,u) := h.allocate obj
  let (.normal (.object id),t) ← defineProperty .object hooks u u.nodes.length
    (.object objectProto) k (.object j) | none
  guard (id == objectProto)
  pure t

theorem from_proposal {h k o t} (ok : define h k o = some t) :
    let (j,u) := h.allocate o
    ∃ d v before after, toDescriptor hooks u u.nodes.length (.object j) = some (.normal d,v) ∧
      d.valid = true ∧ v.node objectProto = some before ∧ Applied before k d after ∧
      t.node objectProto = some after ∧ t = v.setNode objectProto after := by
  obtain ⟨⟨r,w⟩,introduced,ok⟩ := unpack ok
  cases r with
  | normal val =>
    cases val with
    | object i =>
      obtain ⟨_,id,ok⟩ := unpack ok
      cases ok
      have eq := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded id)
      subst i
      exact Objects.Properties.successful_definition introduced
    | _ => cases ok
  | _ => cases ok

def inherited (s : String) (n : Nat) : Option Store :=
  define initial (key s) {fresh with properties := [
    (key "value",.fresh (num n)),(key "writable",.fresh (flag false)),(key "configurable",.fresh (flag true))]}

def poisoned (msg : Text) : Option Store :=
  let (f,h) := initial.allocate (fn functionProto "set" 0)
  let h := {h with extra := {h.extra with poison := some (f,msg)}}
  define h magic {fresh with properties := [(key "set",.fresh (.object f))]}

theorem poison_live {msg h} (ok : poisoned msg = some h) :
    ∃ f, h.extra.poison = some (f,msg) ∧
      own h objectProto magic = some (.accessor (some legacyGet) (some f) false true) ∧
      h.extra.trace = [] := by
  have computed : poisoned msg = some _ := rfl
  rw [computed] at ok
  cases ok
  exact ⟨_,rfl,rfl,rfl⟩

theorem poison_fires {h : Store} {f msg} (ready : h.extra.poison = some (f,msg)) (i p : ObjectId) :
    ∃ e t, calls f (.object i) [.object p] h = (.throwValue (.object e),t) ∧
      t.extra.trace = h.extra.trace ++ [.raised f msg] ∧
      t.node e = some {prototype := some errorProto} := by
  let u := h.allocate {prototype := some errorProto}
  refine ⟨u.1,log u.2 (.raised f msg),?_,rfl,h.node_allocate _⟩
  rw [calls,ready]
  change (if (f == f) = true then _ else _) = _
  rw [ite_eq_left (show (f == f) = true from Nat.beq_refl f)]

end JsProof.Test262.LiteralProto
