import Test262RestCapture
import Test262TargetSuperClass
import ObjectArrayEnds

/-!
A three-element loop rechecks the arguments length at every guard. Each iteration gets the indexed argument, invokes the ordinary-array push plan, proves no inherited indexed setter is intercepted, places the value and updates length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestSubclass
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken)
open ArrayScripts (arrayProto)
open Objects.Assign (lengthKey indexKey)
open RestArguments (object capture Captured global numbers number message same)
open FunctionNew (Store deny)
open TargetSuper (fresh origin extendsFrom constructor proto lexically)

structure Triple where
  x : Nat
  y : Nat
  z : Nat
  deriving Repr, Lean.ToExpr

def Triple.values (p : Triple) : List V := [num p.x,num p.y,num p.z]

/-- Isolate the array registry from the ordinary heap. Only the newly
allocated array's tag is queried in this projection. -/
def view (h : Store) : ArrayScripts.Realm := ⟨h.nodes,{}⟩

def all (h : Store) (i : Nat) (p : Triple) :=
  Arguments.Apply.Listed deny h i p.values

theorem full (p : Triple) {h : Store} {i : Nat} (live : h.node i = some (object p.values)) :
    all h i p := by
  have get (k : Key) {v} (own : (object p.values).own k = some (.fresh v)) :
      Get deny h i k (.object i) 1 (.normal v,h) := ⟨_,.own live own,.data⟩
  have len : Get deny h i lengthKey (.object i) 1 (.normal (num 3),h) :=
    ⟨_,.own live (show (object p.values).own lengthKey = some (Arrays.lengthDesc 3 true) from rfl),.data⟩
  exact ⟨.ofNat 3,len,.next (get _ rfl) (.next (get _ rfl) (.next (get _ rfl) .done))⟩

def Step (h : Store) (src dst n : Nat) (before : List V) (v : V) (t : Store) :=
  let after := object (before ++ [v])
  n < 3 ∧ n = before.length ∧
  Get deny h src lengthKey (.object src) 1 (.normal (num 3),h) ∧
  Get deny h src (indexKey n) (.object src) 1 (.normal v,h) ∧
  h.node dst = some (object before) ∧
  Get deny h dst lengthKey (.object dst) 1 (.normal (num n),h) ∧
  Search h dst (indexKey n) 3 none ∧
  (ArrayEnds.insert dst n n [v]).script = [.put dst n v,.resize dst (n+1)] ∧
  Arrays.writeElement (object before) n true (indexKey n) v = (true,after) ∧
  Arrays.resize after (n+1) (n+1) = (true,after) ∧
  t = h.setNode dst after

def Copied (h : Store) (src rest dst : Nat) (p : Triple) (out : Store) :=
  let a := num p.x
  let b := num p.y
  let c := num p.z
  let empty := (h.allocate (object [])).2
  let one := (h.allocate (object [a])).2
  let two := (h.allocate (object [a,b])).2
  h.nodes.length = dst ∧ h.node dst = none ∧
  Step empty src dst 0 [] a one ∧ Step one src dst 1 [a] b two ∧
  Step two src dst 2 [a,b] c out ∧
  Get deny out src lengthKey (.object src) 1 (.normal (num 3),out) ∧
  ¬ (3 < 3) ∧ rest ≠ dst ∧
  all out dst p ∧ all out rest p ∧ out.node dst = some (object p.values) ∧
  out.node rest = some (object p.values)

def copy (h : Store) (p : Triple) := (h.allocate (object p.values)).2

theorem no_alias (ok : Copied h src rest dst p t) :
    rest ≠ dst ∧ all t dst p ∧ all t rest p :=
  ⟨ok.2.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2.2.2.1⟩

end JsProof.Test262.RestSubclass
