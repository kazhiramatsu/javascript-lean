import Test262ReferenceDeleteState

/-!
The output tracks the global and the allocated object across deletion. A declared alias and a missing binding agree at the first typeof check. They differ in the descriptor created by assignment and the outcome of deleting the name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceDelete
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects
open Objects.Compound
open WithEval (globalScope)
open AnnexProperty (allowed permit)

inductive Form where
  | direct | declared | alias (bound : Bool)
  deriving Lean.ToExpr, DecidableEq

def Form.names : Form → List String
  | .direct => []
  | .declared => ["y","result"]
  | .alias true => ["obj","__ref"]
  | .alias false => ["obj"]

def Form.sloppy : Form → Bool
  | .direct => false
  | _ => true

structure Report where
  before : Heap
  after : Heap
  deleted : Bool
  last : Text

def undef := ascii "undefined"
def object := ascii "object"

def direct (strict : Bool) : Option Report := do
  let (.normal (),s) ← createY strict (start []) | none
  let (.normal result,t) ← deleteY strict s | none
  let (.normal actual,u) ← getY strict t | none
  let (expected,w) ← read "undefined" strict u
  guard (actual = expected)
  pure ⟨s,w,result,undef⟩

def declaration : Option Report := do
  let s ← put "y" (constant (num 1)) (start Form.declared.names)
  let t ← put "result" (removal "y") s
  let (result,w) ← read "result" false t
  guard (result = flag false)
  let (y,u) ← read "y" false w
  guard (y = num 1)
  pure ⟨s,u,false,undef⟩

def aliases (bound : Bool) : Option Report := do
  let (pre,h) ← inspected "__ref" (start (Form.alias bound).names)
  guard (pre = undef)
  let h ← put "obj" construct h
  let s ← put "__ref" (fetch false "obj") h
  let (initialized,s) ← inspected "__ref" s
  guard (initialized ≠ undef)
  let (.normal result,t) ← remove "__ref" s | none
  let (post,t) ← inspected "__ref" t
  let (dst,t) ← inspected "obj" t
  guard (dst = object)
  pure ⟨s,t,result,post⟩

def execute (strict : Bool) : Form → Option Report
  | .direct => direct strict
  | .declared => if strict then none else declaration
  | .alias bound => if strict then none else aliases bound

def cell (v : V) (config := false) : Descriptor := .data v true true config

def state (g : Object) : Heap := (start []).setNode 0 g

def saved (g : Object) := ((state g).allocate ordinary).2

def created := global.put (key "obj") (cell (.object 4))

def aliased (bound : Bool) := created.put (key "__ref") (cell (.object 4) (!bound))

def expected : Form → Report
  | .direct => ⟨state (global.put y (cell (num 1) true)),start [],true,undef⟩
  | .declared =>
    let g := global.put y (cell (num 1))
    ⟨state (g.put (key "result") (cell .undef)),state (g.put (key "result") (cell (flag false))),
      false,undef⟩
  | .alias bound =>
    ⟨saved (aliased bound),saved (if bound then aliased true else created),
      !bound,if bound then object else undef⟩

theorem performed (strict : Bool) (f : Form) (mode : f.sloppy = false ∨ strict = false) :
    execute strict f = some (expected f) := by
  cases f with
  | direct => cases strict <;> rfl
  | declared => cases strict <;> first | rfl | rcases mode with m|m <;> cases m
  | alias b => cases strict <;> cases b <;> first | rfl | rcases mode with m|m <;> cases m

theorem invalid (f : Form) (mode : f.sloppy = true) :
    execute true f = none := by cases f <;> first | rfl | cases mode

theorem preBinding (bound : Bool) :
    let h := start (Form.alias bound).names
    Env.Resolves (context "__ref" false) h [globalScope]
      (.normal (if bound then some globalScope else none),h) ∧
    inspected "__ref" h = some (undef,h) := by
  cases bound <;> exact ⟨Env.resolve_iff.mp rfl,rfl⟩

theorem suffix (bound : Bool) :
    let r := expected (.alias bound)
    own r.before "__ref" = some (cell (.object 4) (!bound)) ∧
    own r.after "__ref" = (if bound then some (cell (.object 4)) else none) ∧
    own r.after "obj" = some (cell (.object 4)) ∧
    r.after.node 4 = some ordinary ∧
    Deletion.Removed r.before 0 (key "__ref") (.normal (!bound),r.after) := by
  cases bound <;> exact ⟨rfl,rfl,rfl,rfl,Deletion.remove_iff.mp rfl⟩

theorem unchangedObject {x h s b t i}
    (selected : Env.Resolves (context x false) h [globalScope] (.normal (some globalScope),s))
    (ok : remove x h = some (.normal b,t)) (other : i ≠ 0) :
    t.node i = s.node i ∧
    (b = false → t = s) ∧
    (b = true → own t x = none ∧ ∀ y, key y ≠ key x → own t y = own s y) := by
  rw [chosen selected] at ok
  have gone := Deletion.remove_iff.mp ok
  refine ⟨(gone.frame other).1,?_,?_⟩
  · intro denied
    subst b
    exact gone.denied.1
  · intro yes
    subst b
    obtain ⟨g,g',before,after,miss,_,_,kept⟩ := gone.gone
    unfold own
    rw [after]
    refine ⟨miss,?_⟩
    intro q diff
    rw [before]
    exact kept _ diff

end JsProof.Test262.ReferenceDelete
