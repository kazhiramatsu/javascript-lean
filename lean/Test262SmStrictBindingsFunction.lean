import Test262SmStrictBindingsCells
import Test262FunctionNewRealm

/-!
A strict signature counts its simple formal names alone. Local var declarations are checked independently and never determine the function length. No body executes during script instantiation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictBindings
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open Objects.TopLevel (Env Goal Cell)
open Negative.Bindings (Parameter boundNames)


abbrev Store := Heap Unit

def allocate (h : Store) (name : String) (arity : Nat) := FunctionNew.ordinary h name arity

def noCalls : Calls Unit := fun _ _ _ h => (.typeError,h)

structure Made (h : Store) (name : String) (arity id : Nat) (t : Store) : Prop where
  create : allocate h name arity = (id,t)
  fresh : h.node id = none
  prototype : t.node h.nodes.length = some (FunctionNew.ordinaryPrototype id)
  function : t.node id = some (FunctionNew.ordinaryFunction name arity h.nodes.length)
  length : Get SmStrictBindings.noCalls t id (key "length") (.object id) 1 (.normal (num arity),t)
  kept : ∀ i o, h.node i = some o → t.node i = some o

theorem made (h name arity) :
    Made h name arity (allocate h name arity).1 (allocate h name arity).2 := by
  obtain ⟨_,_,new,proto,fn,kept,_⟩ := FunctionNew.pair h name arity
  exact ⟨rfl,new,proto,fn,⟨_,.own fn rfl,.data⟩,kept⟩

def form (m : Bool) (ps : List String) : SmStrictFormals.Form :=
  ⟨m,true,.function,some "f",ps.map Parameter.simple⟩

def checkedForm (m : Bool) (ps xs : List String) :=
  !(form m ps).invalid && SmStrictFormals.clear xs

theorem bound (ps : List String) : boundNames (ps.map Parameter.simple) = ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,boundNames,ih]
    rfl

structure Declares (m : Bool) (ps xs : List String) : Prop where
  legal : (form m ps).Legal
  locals : ∀ n ∈ xs, Negative.Names.restricted n = false
  unique : ps.Nodup
  published : ∃ i t, ∃ env : Env, Made FunctionNew.start "f" ps.length i t ∧
    env = TopLevel.globalWrite base (key "f") (.object i) ∧
    env.read (.script m) (key "f") = some (.object i) ∧
    env.target.own (key "f") = some (TopLevel.varProperty (.object i))

theorem formal_iff {m ps xs} : checkedForm m ps xs = true ↔ Declares m ps xs := by
  unfold checkedForm
  rw [Bool.and_eq_true,Bool.not_eq_true',SmStrictFormals.legal_iff,SmStrictFormals.clear_iff]
  refine ⟨?_,fun h => ⟨h.legal,h.locals⟩⟩
  rintro ⟨head,body⟩
  refine ⟨head,body,?_,_,_,_,made _ _ _,rfl,TopLevel.read_script (env:=base) rfl m _,
    Object.own_put ..⟩
  have nodup : (boundNames (ps.map Parameter.simple)).Nodup :=
    head.signature.alwaysUnique (.inr (.inl rfl))
  rw [bound] at nodup
  exact nodup

end JsProof.Test262.SmStrictBindings
