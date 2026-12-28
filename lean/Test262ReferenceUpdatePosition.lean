import Test262ReferenceDeleteRun
import Test262CompoundArithmetic
import ObjectUpdate
import ObjectDefineProperties

/-!
Primitive ToNumeric reuses the existing binary64 and string conversions. Prefix and postfix update the same reference. Their expression values coincide for NaN. SameValue and strict equality diverge on this exact output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceUpdate
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects
open Objects.Compound
open WithEval (globalScope)
open AnnexProperty (allowed permit)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open Objects.Update (Position Operation)
open Compound.ArithmeticNumber (sum)

abbrev World := Objects.Heap Unit

def nan : V := .primitive (.number .nan)

def conversion : Conversion.Operations Unit where
  get _ _ _ := none
  callable _ _ := false
  call _ _ _ _ := none

def arithmetic : Arithmetic Unit := ⟨conversion,0,Compound.numeric,Compound.compute⟩

def lexical (strict : Bool) (x : String) :
    Objects.Update.Actions Unit (Option Env.Record) Env.Record :=
  let c := context x strict
  ⟨fun h => Env.resolve c h [globalScope], Env.read c, arithmetic, sum, Env.write c⟩

def source (strict : Bool) (globalThis : Bool) (h : World) :
    Option (Outcome Unit ObjectId) := do
  if globalThis then pure (.normal 0,h)
  else
    let (.object i,t) ← read "__map" strict h | none
    pure (.normal i,t)

def slot (isGlobal : Bool) := if isGlobal then key "x" else key "foo"

def member (strict isGlobal : Bool) :
    Objects.Update.Actions Unit ObjectId ObjectId where
  resolve := source strict isGlobal
  read h i :=
    (Objects.get (context "" strict).calls h i (slot isGlobal) (.object i) h.nodes.length).map
      (Outcome.map fun v => (i,v))
  arithmetic := arithmetic
  sum := sum
  write h i v :=
    (Objects.set (context "" strict).calls h i (slot isGlobal) v (.object i) h.nodes.length).map
      (setResult strict)

def op (pos : Position) : Operation := ⟨.inc,pos⟩

theorem numeric_old (h : World) :
    Converted arithmetic .sub h .undef (.normal nan,h) ∧
    Converted arithmetic .sub h (str "bar") (.normal nan,h) ∧
    Objects.Update.adjust sum .inc nan = some nan :=
  ⟨convert_iff.mp rfl,convert_iff.mp rfl,rfl⟩

theorem compared :
    Properties.same nan nan = true ∧ GeneratorMeta.strict nan nan = false :=
  ⟨rfl,rfl⟩

theorem same_update {L R : Type} {a : Objects.Update.Actions Unit L R}
    {h t u s w : World} {l : L} {r : R} {v : V}
    (resolved : a.resolve h = some (.normal l,t))
    (read : a.read t l = some (.normal (r,v),u))
    (cast : Converted a.arithmetic .sub u v (.normal nan,s))
    (add : a.sum = sum)
    (wrote : a.write s r nan = some (.normal (),w)) (pos : Position) :
    Objects.Update.Executes a (op pos) h (.normal nan,w) := by
  refine Objects.Update.normal_iff.mpr ⟨l,t,r,v,u,nan,s,nan,resolved,read,cast,?_,wrote,?_⟩
  · rw [add]
    rfl
  · cases pos <;> rfl

theorem member_effect {strict isGlobal pos h v w}
    (ok : Objects.Update.Executes (member strict isGlobal) (op pos) h (.normal v,w)) :
    ∃ i t u s raw old new,
      source strict isGlobal h = some (.normal i,t) ∧
      Objects.Get (context "" strict).calls t i (slot isGlobal) (.object i) t.nodes.length
        (.normal raw,u) ∧
      Converted arithmetic .sub u raw (.normal old,s) ∧
      Objects.Update.adjust sum .inc old = some new ∧
      (Objects.set (context "" strict).calls s i (slot isGlobal) new (.object i)
        s.nodes.length).map (setResult strict) = some (.normal (),w) ∧
      (op pos).returned old new = v := by
  obtain ⟨i,t,r,raw,u,old,s,new,resolved,got,cast,add,wrote,eq⟩ := Objects.Update.normal_iff.mp ok
  obtain ⟨⟨status,z⟩,lookup,matchRead⟩ := Assign.map_some got
  cases status <;> cases matchRead
  exact ⟨_,_,_,_,_,_,_,resolved,Objects.get_iff.mpr lookup,cast,add,wrote,eq⟩

end JsProof.Test262.ReferenceUpdate
