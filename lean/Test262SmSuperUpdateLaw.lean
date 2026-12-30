import Test262SmSuperUpdateRead
import Test262CompoundArithmetic
import Test262NumberText

/-!
Get undefined from the super base, convert to NaN and write back only to the receiver. Both signs and both positions yield NaN. The converted key is retained by the location.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperUpdate
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)



open SmSuperDispatch (number)
open Values (Number)
open Objects.Update (Operation Direction Position)

def nan : V := .primitive (.number .nan)
def numeric : Hooks Unit :=
  {hooks with toKey := fun h v => do
    let .primitive (.number n) := v | none
    pure (.normal (.string (← NumberText.render n)),h)}

def arithmetic : Objects.Compound.Arithmetic Unit where
  conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
  symbol := 11
  numeric := Compound.numeric
  compute := Compound.compute

def sum := Compound.ArithmeticNumber.sum

theorem decimal : NumberText.render (.ofNat 1) = some [49] := by decide +kernel
theorem toKey (h : Store) : Objects.Compound.Property.key numeric h (num 1) =
    some (.normal (key "1"),h) :=
  repack decimal rfl

def pending (recv : Nat) : SuperRef.Pending := ⟨.object 0,num 1,.object recv⟩
def location (recv : Nat) : SuperRef.Location := ⟨.object 0,key "1",.object recv⟩
def act (strict : Bool) (home recv : Nat) :=
  SuperRef.update numeric strict home (constant (.object recv)) (constant (num 1)) arithmetic sum

structure Updated (h : Store) (home recv : Nat) (t : Store) : Prop where
  absent : Get deny h 0 (key "1") (.object recv) h.nodes.length (.normal .undef,h)
  resolved : SuperRef.resolve home (constant (.object recv)) (constant (num 1)) h =
    some (.normal (pending recv),h)
  capture : SuperRef.Read numeric h (pending recv) (.normal (location recv,.undef),h)
  converted : Objects.Compound.Converted arithmetic .sub h .undef (.normal nan,h)
  stores : Set deny h 0 (key "1") nan (.object recv) h.nodes.length (.normal true,t)
  executed : ∀ strict op, Update.Executes (act strict home recv) op h (.normal nan,t)
  written : Get deny t recv (key "1") (.object recv) 1 (.normal nan,t)

theorem applyStep (hook : Hooks Unit) {strict home recv h t} (op : Operation)
    (ref : SuperRef.resolve home (constant (.object recv)) (constant (num 1)) h =
        some (.normal (pending recv),h))
    (got : SuperRef.read hook h (pending recv) = some (.normal (location recv,.undef),h))
    (conv : Objects.Compound.Converted arithmetic .sub h .undef (.normal nan,h))
    (write : SuperRef.write hook strict h (location recv) nan = some (.normal (),t)) :
    Update.Executes (SuperRef.update hook strict home (constant (.object recv)) (constant (num 1))
      arithmetic sum) op h (.normal nan,t) := by
  refine Update.normal_iff.mpr ⟨pending recv,h,location recv,.undef,h,nan,h,nan,ref,got,
    conv,?_,write,?_⟩
  · change Update.adjust sum op.dir nan = some nan
    cases op.dir <;> rfl
  · cases op with | mk dir pos => cases pos <;> rfl

theorem updated {h : Store} {home recv : Nat} {o r : Object}
    (node : h.node home = some o) (link : o.prototype = some 0)
    (root : h.node 0 = some FunctionNew.root) (live : h.node recv = some r)
    (empty : r.own (key "1") = none) (allowed : r.extensible = true) :
    Updated h home recv (h.setNode recv (r.put (key "1") (.fresh nan))) := by
  let t := h.setNode recv (r.put (key "1") (.fresh nan))
  have found : Search h 0 (key "1") h.nodes.length none :=
    Search.mono (.missing (n:=0) root rfl rfl) (Heap.node_lt root)
  have missing : Get deny h 0 (key "1") (.object recv) h.nodes.length (.normal .undef,h) :=
    ⟨none,found,.absent⟩
  have ref : SuperRef.resolve home (constant (.object recv)) (constant (num 1)) h =
      some (.normal (pending recv),h) :=
    SuperRef.resolved.mpr ⟨h,o,rfl,rfl,node,congrArg Prototypes.encode link.symm⟩
  have got : SuperRef.read numeric h (pending recv) =
      some (.normal (location recv,.undef),h) :=
    SuperRef.normal_read.mpr ⟨0,h,key "1",h,rfl,toKey h,missing,rfl⟩
  have conv : Objects.Compound.Converted arithmetic .sub h .undef (.normal nan,h) :=
    Objects.Compound.convert_iff.mp rfl
  have store : Set deny h 0 (key "1") nan (.object recv) h.nodes.length (.normal true,t) :=
    ⟨none,found,.absent (.create live empty allowed)⟩
  have write (s : Bool) : SuperRef.write numeric s h (location recv) nan =
      some (.normal (),t) :=
    SuperRef.write_iff.mpr (.normal (x:=0) (t:=h) rfl ⟨_,store,by cases s <;> rfl⟩)
  refine ⟨missing,ref,SuperRef.read_iff.mp got,conv,store,?_,
    ⟨_,.own (Heap.node_setNode live _) (Object.own_put ..),.data⟩⟩
  intro strict op
  exact applyStep numeric op ref got conv (write strict)

end JsProof.Test262.SmSuperUpdate
