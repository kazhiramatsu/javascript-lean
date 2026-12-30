import Test262ScriptReceiverFrame

/-!
Both Script-level declarations are installed before either body runs. Only the two freshly constructed ordinary receivers reach Object.prototype.toString. Its inherited method, missing tag and Object fallback are checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScriptReceiver
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open TopLevel (varProperty)
open GeneratorMeta (hidden fn unpack repack)
open SimpleFormal (Created created)

def tagOps : Tagging.Operations Unit where
  realm := ⟨0,fun _ => none,fun _ _ _ => ()⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get := fun h id k v => Objects.get deny h id k v 3

def tag := str "[object Object]"

structure Seen (h : Store) (id : Nat) : Prop where
  self : Get deny h id selfKey (.object id) 1 (.normal (.object id),h)
  toString : Get deny h id methodKey (.object id) 3 (.normal (.object 6),h)
  callable : h.node 6 = some method
  missing : Get deny h id Tagging.tagKey (.object id) 3 (.normal .undef,h)
  description : Tagging.Describes tagOps h (.object id) (.normal tag,h)

theorem seen {h id}
    (same : Objects.get deny h id selfKey (.object id) 1 = some (.normal (.object id),h))
    (lookup : Objects.get deny h id methodKey (.object id) 3 = some (.normal (.object 6),h))
    (methodId : h.node 6 = some method)
    (missing : Objects.get deny h id Tagging.tagKey (.object id) 3 = some (.normal .undef,h))
    (tagged : Tagging.run tagOps h (.object id) = some (.normal tag,h)) : Seen h id :=
  ⟨get_iff.mpr same,get_iff.mpr lookup,methodId,get_iff.mpr missing,Tagging.sound tagged⟩

def firstName (setter : Bool) := if setter then "SetThis" else "ReturnThis"
def lastName (setter : Bool) := if setter then "SetEvalThis" else "ReturnEvalThis"

def declare (h : Store) (name : String) (id : Nat) (o : Object) :=
  let t := (FunctionNew.ordinary h name 0).2
  t.setNode 4 (o.put (key name) (varProperty (.object id)))

def left (setter : Bool) := declare initial (firstName setter) 8 host
def partialHost (setter : Bool) :=
  host.put (key (firstName setter)) (varProperty (.object 8))
def named (setter : Bool) := declare (left setter) (lastName setter) 10 (partialHost setter)

structure Declared (setter : Bool) : Prop where
  first : Created ⟨none,[]⟩ (firstName setter) initial (GlobalVar.env host)
  firstBinding : GlobalVar.FunctionBound 4 deny (FunctionNew.ordinary initial (firstName setter) 0).2
    (key (firstName setter)) 8 (left setter)
  second : Created ⟨none,[]⟩ (lastName setter) (left setter) (GlobalVar.env (partialHost setter))
  secondBinding : GlobalVar.FunctionBound 4 deny
    (FunctionNew.ordinary (left setter) (lastName setter) 0).2
    (key (lastName setter)) 10 (named setter)
  kept : Get deny (named setter) 4 (key (firstName setter)) global 1
    (.normal (.object 8),named setter)

theorem declared (setter : Bool) : Declared setter := by
  cases setter <;> exact ⟨created ..,GlobalVar.functionBound _ rfl,created ..,
    GlobalVar.functionBound _ rfl,get_iff.mpr rfl⟩

def CallGlobal (h : Store) (id : Nat) (nested : Bool) :=
  Found h ∧ bare h id false nested = some global ∧ bare h id true nested = some .undef

theorem call_global {h : Store} (found : Found h) (id : Nat) (nested : Bool) :
    CallGlobal h id nested := ⟨found,ordinary found _ _ _,ordinary found _ _ _⟩

def returned := Declared false ∧ CallGlobal (named false) 8 false ∧
  CallGlobal (named false) 10 true

theorem both_calls : returned :=
  ⟨declared _,call_global (get_iff.mpr rfl) _ _,call_global (get_iff.mpr rfl) _ _⟩

def firstInstance := withSelf (named true) 7 11
def lastInstance := withSelf firstInstance 9 12

structure BothNew (strict : Bool) : Prop where
  declarations : Declared true
  first : Constructed strict false (named true) 8 7 11
  output : Seen firstInstance 11
  reread : Get deny firstInstance 4 (key (lastName true)) global 1
    (.normal (.object 10),firstInstance)
  second : Constructed strict true firstInstance 10 9 12
  finalOutput : Seen lastInstance 12
  kept : Seen lastInstance 11

theorem constructors (strict : Bool) : BothNew strict := by
  exact ⟨declared _,built rfl rfl rfl (get_iff.mpr rfl) rfl,
    seen rfl rfl rfl rfl rfl,get_iff.mpr rfl,
    built rfl rfl rfl (get_iff.mpr rfl) rfl,seen rfl rfl rfl rfl rfl,
    seen rfl rfl rfl rfl rfl⟩

end JsProof.Test262.ScriptReceiver
