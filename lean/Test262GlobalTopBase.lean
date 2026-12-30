import ObjectCompoundEnv
import ObjectDeleteOperator
import ObjectGlobalVar
import ObjectDefineOwn
import Test262DirectiveRead

/-!
Script this is a value. Show that an unresolvable sloppy assignment creates a configurable property, while a var declaration uses a nonconfigurable one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalTop
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
abbrev V := Objects.Value

abbrev Store := Heap Unit

def blank : Store := ⟨[{}],()⟩
def rw (v : V) := Descriptor.data v true true true
def own (s : Store) (k : Key) : Option Descriptor := (s.node 0).bind (·.own k)
def global (strict : Bool) := (TopLevel.Goal.script strict).thisValue 0

def context (strict : Bool) (name : String) (call : Calls Unit) : Compound.Env.Context Unit :=
  ⟨(bytes name).map Char.toNat,strict,0,call,fun _ _ => none,fun _ _ _ => none,
    fun h => (.object h.nodes.length,{h with nodes := h.nodes ++ [{}]})⟩

def absent : Calls Unit := fun _ _ _ h => (.typeError,h)

def missing (strict : Bool) (x : String) (h : Store) :=
  let c := context strict x absent
  Compound.Env.resolve c h [.object 0 false] = some (.normal none,h) ∧
  Compound.Env.read c h none =
    some (.throwValue (.object h.nodes.length),{h with nodes := h.nodes ++ [{}]})

theorem delete_this (strict : Bool) (hooks : Deletion.Hooks S E) (h : Heap S)
    (id : ObjectId) :
    Deletion.Applied hooks strict h
      (.value ((TopLevel.Goal.script strict).thisValue id)) (.normal true,h) :=
  Deletion.apply_iff.mp rfl

def named (k : Key) (d : Descriptor) : Store := ⟨[({} : Object).put k d],()⟩
def fixed (k : Key) (v : V) := named k (varProperty v)

def Initialized (strict : Bool) (k : Key) (v : V) :=
  GlobalVar.Introduced 0 strict blank k (fixed k .undef) ∧
  GlobalVar.Placed 0 absent strict (fixed k .undef) k v (fixed k v)

theorem initialized (strict : Bool) (k : Key) (v : V) :
    Initialized strict k v := by
  refine ⟨GlobalVar.introduced rfl _,GlobalVar.placed _ ?_ _⟩
  change (do
    guard (f:=Option) ((({} : Object).put k (varProperty .undef)).own k = some (varProperty .undef))
    return (fixed k .undef).setNode 0 ((({} : Object).put k (varProperty .undef)).put k (varProperty v)) : Option Store) = _
  rw [Object.own_put]
  have gate : guard (f := Option) (some (varProperty .undef) = some (varProperty .undef)) =
      some () := by unfold guard;rw [ite_eq_left rfl]; rfl
  rw [gate]
  change some (⟨[{properties := if k = k then [(k,varProperty v)]
    else [(k,varProperty .undef),(k,varProperty v)]}],()⟩ : Store) = _
  rw [ite_eq_left rfl]
  rfl

def namedX (declared : Bool) (n : Nat) :=
  if declared then fixed (key "x") (number n) else named (key "x") (rw (number n))

def Assignment (declared : Bool) (n : Nat) :=
  let s := namedX declared n
  let t := if declared then s else blank
  (if declared then Initialized false (key "x") (number n)
   else Compound.Env.resolve (context false "x" absent) blank [.object 0 false] =
      some (.normal none,blank) ∧
      Objects.Set absent blank 0 (key "x") (number n) (global false) 1 (.normal true,s)) ∧
  Get absent s 0 (key "x") (global false) 1 (.normal (number n),s) ∧
  Deletion.Removed s 0 (key "x") (.normal (!declared),t) ∧
  Deletion.enforce false (.normal (!declared),t) = (.normal (!declared),t) ∧
  own t (key "x") = if declared then some (varProperty (number n)) else none

theorem assignment (declared : Bool) (n : Nat) : Assignment declared n := by
  cases declared
  · exact ⟨⟨rfl,set_iff.mpr rfl⟩,get_iff.mpr rfl,Deletion.remove_iff.mp rfl,rfl,rfl⟩
  · exact ⟨initialized ..,get_iff.mpr rfl,Deletion.remove_iff.mp rfl,rfl,rfl⟩

end JsProof.Test262.GlobalTop
