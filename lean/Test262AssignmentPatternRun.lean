import Test262AssignmentPatternRead

/-!
Reuse Script var instantiation, ordinary property definition and the
assignment reference machine. Read the source twice, resolving each
destination before its corresponding Get.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentPattern
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open CompoundAccess (require_eq)
open AssignmentVariable (Expr Command Link Steps)

def declarations : List Command :=
  [.declare "value" none,.declare "result" none,.declare "x" none,.declare "y" none]

def reset : Command :=
  .effect ⟨[.binding "result",.binding "x",.binding "y"],.literal (.primitive .null)⟩

def variable_ (x : String) : AssignmentVariable.Expr := ⟨[],.read (.binding x)⟩

def assertions (checks : Checks) : List Command := [
  .compare .same (variable_ "result") (variable_ "value"),
  .compare .same (variable_ "x") ⟨[],.literal checks.x⟩,
  .compare .same (variable_ "y") ⟨[],.literal checks.y⟩]

def define (p : Program) : Expression State := fun h => do
  let (id,t) := h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  let (desc,u) := ObjectBox.literalObject t [(key "value",p.data)]
  let (.normal value,w) ← Objects.Properties.defineProperty .object CompoundWrite.descriptorHooks
    u u.nodes.length (.object id) (.string p.field) desc | none
  guard (decide (value = .object id))
  let installed ← w.node id
  guard (decide (installed.own (.string p.field) = some (.data p.data false false false)))
  guard (decide (installed.prototype = some ObjectBox.Brand.ordinary.prototype))
  return (.normal value,w)

def write (strict : Bool) (name : String) (rhs : Expression State) :=
  AssignmentVariable.Target.assign strict rhs (.binding name)

def readProperty (obj : ObjectId) (field : Text) : Expression State := fun h =>
  Objects.get CompoundAccess.plain.calls h obj (.string field) (.object obj) h.nodes.length

def pair (strict : Bool) (field : Text) : Expression State := fun h => do
  let (.normal (.object obj),t) ← AssignmentVariable.read strict "value" h | none
  let (.normal _,u) ← write strict "x" (readProperty obj field) t | none
  let (.normal _,w) ← write strict "y" (readProperty obj field) u | none
  return (.normal (.object obj),w)

def assign (strict : Bool) (field : Text) (h : World) (checks : Checks) : Option World := do
  let (.normal _,t) ← write strict "result" (pair strict field) h | none
  AssignmentVariable.steps strict t (assertions checks)

def Program.run (strict : Bool) (p : Program) : Option World := do
  let h ← AssignmentVariable.prepare AssignmentVariable.initial declarations
  let (.normal _,t) ← write strict "value" (define p) h | none
  let u ← assign strict p.field t p.first
  let w ← reset.step strict u
  assign strict p.field w p.second

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true
end JsProof.Test262.AssignmentPattern
