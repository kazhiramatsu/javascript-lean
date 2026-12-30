import Test262CommentBindingState
import ObjectBoxing
import ObjectCompoundEnv
import ObjectGlobalVar

/-!
The same failed prototype search supplies undefined to a member but contributes no binding to the global environment. Postfix increment performs a real PutValue, turning the next lookup into a successful read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierRead
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open NumericGlobals (Store Local)
open Compound.Env (Record)

open CommentBinding (nan post)
abbrev V := Objects.Value

def Missing (c : Compound.Env.Context S) (h : Heap S) (i : ObjectId) :=
  Get c.calls h i (.string c.name) (.object i) h.nodes.length (.normal .undef,h) ∧
  Compound.Env.Resolves c h [.object i false] (.normal none,h) ∧
  Compound.Env.read c h none = some (.throwValue (c.referenceError h).1,(c.referenceError h).2)

theorem missing {c : Compound.Env.Context S} {h : Heap S} {i : ObjectId}
    (absent : search h i (.string c.name) h.nodes.length = some none) :
    Missing c h i := by
  refine ⟨get_iff.mpr ?_,.next ?_ .absent,rfl⟩
  · unfold Objects.get; rw [absent]; rfl
  · rw [Compound.Env.has,absent];rfl

def global := Boxing.blank 1
def fresh := key "object"
def y := key "y"
def receiver := Objects.Value.object 0
def start : Store := ⟨[global,{}],{}⟩
def unfilled := global.put fresh (varProperty .undef)
def declared := start.setNode 0 unfilled
def built := (declared.allocate (Boxing.blank 1)).2
def filled := global.put fresh (varProperty (.object 2))
def placed := built.setNode 0 filled
def after := placed.setNode 0 (filled.put y (.fresh nan))
def realm : Boxing.Realm Local := ⟨1,fun _ => none,fun a _ _ => a⟩

def context (strict : Bool) (name : String) : Compound.Env.Context Local :=
  ⟨(bytes name).map Char.toNat,strict,0,NumericGlobals.getter,fun _ _ => none,fun _ _ _ => none,
    fun h => (.object h.nodes.length,{h with nodes := h.nodes ++ [{}]})⟩

def lookup (strict : Bool) (name : String) (h : Store) (v : V) :=
  let root := Record.object 0 false
  let c := context strict name
  Compound.Env.Resolves c h [root] (.normal (some root),h) ∧
  Compound.Env.read c h (some root) = some (.normal (root,v),h)

def Constructed (strict : Bool) :=
  let call := NumericGlobals.getter
  GlobalVar.Introduced 0 strict start fresh declared ∧
  (TopLevel.Goal.script strict).thisValue 0 = receiver ∧
  Get call declared 0 (key "x") receiver 2 (.normal .undef,declared) ∧
  declared.node 2 = none ∧ Boxing.Executes realm declared .construct .undef ⟨.normal 2,built,[]⟩ ∧
  GlobalVar.Placed 0 call strict built fresh (.object 2) placed ∧
  lookup strict "object" placed (.object 2) ∧
  Get call placed 2 (key "prop") (.object 2) 3 (.normal .undef,placed)

theorem constructed (strict : Bool) : Constructed strict :=
  ⟨GlobalVar.introduced rfl _,rfl,get_iff.mpr rfl,rfl,Boxing.run_iff.mp rfl,
   GlobalVar.placed _ rfl _,⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,get_iff.mpr rfl⟩

def actions (strict : Bool) : Update.Actions Local Key Key :=
  { CommentBinding.actions strict with
    read := fun h k => do
      let (.normal v,t) ← get NumericGlobals.getter h 0 k receiver h.nodes.length | none
      return (.normal (k,v),t)
    write := fun h k v => do
      let (.normal true,t) ← set NumericGlobals.getter h 0 k v receiver h.nodes.length | none
      return (.normal (),t) }

def Created (strict : Bool) :=
  Missing (context strict "y") placed 0 ∧
  Update.toNumeric (actions strict) placed .undef = some (.normal nan,placed) ∧
  Update.adjust Compound.ArithmeticNumber.sum .inc nan = some nan ∧
  Objects.Set NumericGlobals.getter placed 0 y nan receiver 3 (.normal true,after) ∧
  Update.Executes (actions strict) post placed (.normal nan,after) ∧
  (after.node 0).bind (·.own y) = some (.data nan true true true) ∧
  lookup strict "object" after (.object 2) ∧
  lookup strict "y" after nan ∧
  NumericGlobals.Invoked NumericGlobals.ops .nan after [nan] (.normal true,after)

theorem created (strict : Bool) : Created strict :=
  ⟨missing rfl,rfl,rfl,set_iff.mpr rfl,Update.run_iff.mp rfl,rfl,
    ⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,⟨Compound.Env.resolve_iff.mp rfl,rfl⟩,
    NumericGlobals.invoked_iff.mp rfl⟩

end JsProof.Test262.IdentifierRead
