import Test262IntrinsicVerify
import ObjectIntlFormatRealm
import Test262Reflexivity

/-! Both locale-aware primitives use the own method slots of the formatting
realm. Extend that realm with the constructor and its global binding,
then check the observable function type, writable trial, restore and delete
performed by propertyHelper. No locale-data assumptions are needed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
namespace JsProof.Test262.IntlBigSurface
open Objects Objects.Intl IntrinsicVerify
open GeneratorMeta (key str)
open Intl.Format (Request initial prototype)

inductive Owner where
  | number
  | big

def Owner.name : Owner → String
  | .number => "Number"
  | .big => "BigInt"

def Owner.id : Owner → Nat
  | .number => 1
  | .big => 2

def Owner.fn (k : Owner) := 6 + k.id

def method := "toLocaleString"
def direct : Site := ⟨.function,true,.direct⟩
def query (k : Owner) : IntrinsicVerify.Program :=
  ⟨.path (.member k.name method), str "function", .none,false,.direct,⟨.absent,true,false,true⟩⟩

def point (label : String) (dest : Nat) (update : Bool) :=
  ({} : Object).put (key label) (.data (.object dest) update false update)

def realm (r : Format.Request) (k : Owner) : Layout Bound.Data :=
  let c := ((initial r).allocate (point "prototype" k.id false)).2
  let g := (c.allocate (point k.name 10 true)).2
  ⟨g,11,⟨fun x => decide (x = k.fn ∨ x = 10), fun x => false,by intro _ h; cases h⟩,
   k.id,Format.key,.object k.fn,k.id,Format.key⟩

theorem retains (r : Format.Request) (k : Owner) : Format.Frame r (realm r k).heap :=
  ((Format.start r).allocated _).allocated _

theorem approved (k : Owner) : Approved (query k) direct := by
  cases k <;> exact ⟨by kernel_rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem present (r : Format.Request) (k : Owner) : Prepared (realm r k) (query k) direct := by
  have actual : (realm r k).heap.node k.id = some (prototype k.fn) := by
    cases k
    · exact (retains r .number).number
    · exact (retains r .big).big
  have addr : IntrinsicOwn.HasSlot (realm r k).heap k.id Format.key
      (.data (.object k.fn) true false true) := ⟨_,actual,Object.own_put _ _ _⟩
  refine ⟨⟨.field (i:=10) ?_ ?_,rfl⟩,addr,.function ?_,⟨rfl,rfl⟩,addr⟩
  · exact IntrinsicOwn.reads (o:=point k.name 10 true) (w:=true) (e:=false) (c:=true)
      rfl (Object.own_put _ _ _)
  · exact IntrinsicOwn.reads (o:=point "prototype" k.id false) (w:=false) (e:=false) (c:=false)
      rfl (Object.own_put _ _ _)
  · exact decide_eq_true (Or.inl (rfl : k.fn = k.fn) : k.fn = k.fn ∨ k.fn = 10)

theorem deleted (r : Format.Request) (k : Owner) (call : Calls Bound.Data) :
    Observed (realm r k) (query k) direct ∧
    ∃ t, ProbedAt (realm r k) direct call t ∧
      (∃ o, t.node k.id = some o ∧ o.own Format.key = none) ∧
      ∀ u, ProbedAt (realm r k) direct call u → u = t :=
  (approved k).executes _ _ call (present r k)

def checked (s : String) := match lexAll s with
  | .ok ts => (parse ts).any Program.check
  | .error _ => false

def sample (w : String) :=
  "assert.sameValue(typeof BigInt.prototype.toLocaleString,'function','callable');" ++
  "verifyProperty(BigInt.prototype,'toLocaleString',{configurable:true,enumerable:false,writable:" ++
  w ++ ",});"

example : checked (sample "true") = true := by kernel_rfl
example : checked (sample "false") = false := by kernel_rfl
example : checked (sample "true" ++ "void 0;") = false := by kernel_rfl

#print axioms JsProof.Test262.IntlBigSurface.deleted
#print axioms JsProof.Test262.IntlBigSurface.checked
end JsProof.Test262.IntlBigSurface
