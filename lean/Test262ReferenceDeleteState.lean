import Test262VariableHoistCells
import Test262WithEvalReference
import Test262RelationOrderRead
import ObjectAssignmentEnv
import ObjectDeleteOperator
import Test262AnnexPropertyHeap

/-!
Global var instantiation, unqualified assignment and deletion. The scope is an ordinary global object with no relevant lexical declarations. Resolving the assignment target precedes evaluating the initializer. An identifier delete has no GetValue effect.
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

abbrev Heap := Objects.Heap Unit

def global : Object := {prototype := some 1,properties := [
  hidden "Object" (.object 2) true,(key "undefined",.data .undef false false false)]}

def ordinary : Object := {prototype := some 1}
def objectProto : Object := {properties := [hidden "constructor" (.object 2) true]}

def start (names : List String) : Heap :=
  ⟨[VariableHoist.populate false global (names.map key),objectProto,
    fn 3 "Object" 1 [link 1 false],ordinary],()⟩

def context (x : String) (strict : Bool) : Env.Context Unit :=
  {WithEval.context Unit x strict with
    referenceError := fun h =>
      let (id,t) := h.allocate ordinary
      (.object id,t)}

def read (x : String) (strict : Bool) (h : Heap) :=
  WithEval.fetch (context x strict) [globalScope] globalScope h

def fetch (strict : Bool) (x : String) : Assignment.Env.Right Unit := fun h _ =>
  let c := context x strict
  chain (Env.resolve c h [globalScope]) fun owner t =>
    (Env.read c t owner).map (Objects.Outcome.map Prod.snd)

def actions (strict : Bool) (x : String) (rhs : Assignment.Env.Right Unit) :=
  Assignment.Env.actions (context x strict) 0 [globalScope] rhs

def put (x : String) (rhs : Assignment.Env.Right Unit) (h : Heap)
    (strict := false) : Option Heap := do
  let (.normal _,t) ← Assignment.run (actions strict x rhs) h | none
  pure t

def constant (v : V) : Assignment.Env.Right Unit := fun h _ => some (.normal v,h)

def construct : Assignment.Env.Right Unit := fun h _ => do
  let (.object 2,t) ← read "Object" false h | none
  let (.normal (.object proto),u) ← Objects.get (context "Object" false).calls t 2
    (key "prototype") (.object 2) t.nodes.length | none
  let (i,w) := u.allocate {prototype := some proto}
  pure (.normal (.object i),w)

def inspected (x : String) (h : Heap) : Option (Text × Heap) := do
  let c := context x false
  let (.normal owner,t) ← Env.resolve c h [globalScope] | none
  match owner with
  | none => pure (ascii "undefined",t)
  | some r =>
    let (.normal (_,v),u) ← Env.read c t (some r) | none
    match v with
    | .primitive .undef => pure (ascii "undefined",u)
    | .object i =>
      guard (4 ≤ i)
      let obj ← u.node i
      guard (obj = ordinary)
      pure (ascii "object",u)
    | _ => none

def remove (x : String) (h : Heap) (strict := false) :
    Option (Objects.Outcome Unit Bool) :=
  if strict then none
  else chain (Env.resolve (context x false) h [globalScope]) fun owner t =>
    match owner with
    | none => some (.normal true,t)
    | some (.object i false) => Deletion.remove t i (key x)
    | _ => none

def removal (x : String) : Assignment.Env.Right Unit := fun h _ =>
  (remove x h).map (Objects.Outcome.map flag)

def y := key "y"

def createY (strict : Bool) (h : Heap) :=
  (Objects.set (context "y" strict).calls h 0 y (num 1) (.object 0) h.nodes.length).map
    (setResult strict)

def deleteY (strict : Bool) (h : Heap) := (Deletion.remove h 0 y).map (Deletion.enforce strict)

def getY (strict : Bool) (h : Heap) :=
  Objects.get (context "y" strict).calls h 0 y (.object 0) h.nodes.length

def own (h : Heap) (name : String) : Option Descriptor :=
  (h.node 0).bind fun g => g.own (key name)

theorem declared {xs : List String} {x : String} (fresh : global.own (key x) = none)
    (hit : key x ∈ xs.map key) :
    own (start xs) x = some (VariableHoist.variableSlot false) :=
  VariableHoist.introduced fresh hit false

theorem inserted {x h t strict rhs} :
    put x rhs h strict = some t ↔
    ∃ v, Assignment.Executes (actions strict x rhs) h (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,run,ok⟩ := unpack ok
    cases status <;> cases ok
    exact ⟨_,Assignment.run_iff.mp run⟩
  · rintro ⟨_,ran⟩
    exact repack (Assignment.run_iff.mpr ran) rfl

theorem chosen {x h s}
    (lhs : Env.Resolves (context x false) h [globalScope] (.normal (some globalScope),s)) :
    remove x h = Deletion.remove s 0 (key x) := by
  rw [remove,Env.resolve_iff.mpr lhs]
  rfl

theorem absent {x h s}
    (lhs : Env.Resolves (context x false) h [globalScope] (.normal none,s)) :
    remove x h = some (.normal true,s) ∧ inspected x h = some (ascii "undefined",s) := by
  unfold remove inspected
  dsimp only
  rw [Env.resolve_iff.mpr lhs]
  exact ⟨rfl,rfl⟩

theorem strictName (x : String) (h : Heap) : remove x h true = none := rfl

end JsProof.Test262.ReferenceDelete
