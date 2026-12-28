import Test262AnnexBindingPublication

/-!
Original snapshot reads precede publication or follow it as specified. The two outer Script slots are disjoint from f. A fresh local eval variable is initially undefined and writable. On returning from the procedure only its recorded snapshots remain visible.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBinding
open AnnexEval (State V Home Form Route Literal bindings get write executeBlock evaluate)
open AnnexConflict (start restore Missing)
open GeneratorMeta (num str key repack unpack)

structure Output where
  scope : State
  captured : Objects.Object
  values : List V

def two (s : State) (second : String) (x y : V) (inspectType : Bool) : Option Output := do
  let g ← snapshot second x y
  let a ← AnnexEval.own g "init"
  let b ← AnnexEval.own g second
  let v ← evaluate s b (if inspectType then .functionType else .identity)
  pure ⟨restore .caller s,g,[a,v]⟩

theorem direct_pair (s x y) :
    two s "after" x y false = some ⟨restore .caller s,complete "after" x y,[x,y]⟩ ∧
    two s "changed" x y false = some ⟨restore .caller s,complete "changed" x y,[x,y]⟩ :=
  ⟨rfl,rfl⟩

theorem function_pair (s x y b) (ok : AnnexEval.invoke s y = some b) :
    two s "after" x y true = some
      ⟨restore .caller s,complete "after" x y,[x,str "function"]⟩ := by
  refine repack (stored x y).1 (repack (x := x) rfl (repack (x := y) rfl ?_))
  exact repack (recognizable ok) rfl

def withParam (n : Nat) (form : Form) : Option Output := do
  let s ← bindings .absent .caller true form.declarations (parameter (num n))
  let x ← get s .caller .f
  let t ← executeBlock .caller ⟨form,.undef⟩ s
  let y ← get t .caller .f
  two t "after" x y true

def paramResult (n : Nat) (form : Form) : Output :=
  let s := localState form (num n)
  let t := published .caller s .undef
  ⟨restore .caller t,complete "after" (num n) (AnnexEval.enter s .undef).localF,
    [num n,str "function"]⟩

theorem parameter_reads (n form) : withParam n form = some (paramResult n form) := by
  have data := into_local (num n) form .undef
  have copy := (AnnexEval.executeBlock_iff (b := ⟨form,.undef⟩)).mpr ⟨AnnexEval.selects form,data⟩
  exact repack (with_parameter (num n) form) (repack (x := num n) rfl
    (repack copy (repack data.target (function_pair _ _ _ _ data.call))))

def newBinding (n : Nat) (form : Form) : Option Output := do
  let s ← bindings .absent .caller true form.declarations {}
  let x ← get s .caller .f
  let t ← write .caller .f (num n) s
  let y ← get t .caller .f
  let u ← executeBlock .caller ⟨form,.undef⟩ t
  two u "changed" x y false

def initResult (n : Nat) (form : Form) : Output :=
  let s := localState form (num n)
  let t := published .caller s .undef
  ⟨restore .caller t,complete "changed" .undef (num n),[.undef,num n]⟩

theorem fresh_reads (n form) : newBinding n form = some (initResult n form) :=
  repack (empty_caller form) (repack (x := .undef) rfl
    (repack (mutable form .undef (num n)) (repack (x := num n) rfl
      (repack ((AnnexEval.executeBlock_iff (b := ⟨form,.undef⟩)).mpr ⟨AnnexEval.selects form,into_local _ _ _⟩)
        (direct_pair ..).2))))

theorem no_leak (n form) : Missing (initResult n form).scope :=
  ⟨rfl,rfl,rfl⟩

theorem snapshots_disjoint (x y) :
    (complete "changed" x y).own (key "f") = none ∧
    (complete "after" x y).own (key "f") = none := ⟨rfl,rfl⟩

end JsProof.Test262.AnnexBinding
