import Test262ModuleThenMembership

/-!
One exact request target and full caller syntax. The fixture may store a
closure on a fresh global key, provided the host supplies the checked helper.
Only a Module can request the namespace of the current source. Every caller
must reference the declared target with the same decoded specifier.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

open Objects
open ModuleTree (allowed)

namespace Read

def validExpr : ModuleLive.Expr → Bool
  | .literal _ | .name _ => true
  | _ => false

def declaration : ModuleLive.Declaration → Bool
  | .definition .. | .variable none => true
  | .lexical _ rhs | .variable (some rhs) => validExpr rhs

def permitted (helper : Bool) : ModuleGlobal.Action → Bool
  | .core (.declaration x d) =>
    (x == "*default*" || Realm.available x) && declaration d
  | .core (.publish ..) | .core .empty => true
  | .write (.direct .functionCall) key (.callback x _) =>
    helper && ModuleGlobal.fresh key && Realm.available x
  | _ => false

def required (r : Request) : Bool := r.program.body.any Action.helper

def validate (ctx : Context) (u : Target) (p : Program) : Option Request := do
  let r : Request := ⟨u,p⟩
  guard (decide (p.chain.path = u.name))
  guard (p.frame.entersOnce && required r == ctx.helper)
  guard (u.code.all (permitted ctx.helper))
  guard (Modules.admissible (ModuleLive.record u.project.code))
  return r

def self (ctx : Context) (root : Modules.File) (ts : Tokens) : Option Request := do
  let .module := ctx.goal | none
  let (code,p) ← primary ts <|> live ts <|> contains ts
  validate ctx ⟨root.name,code.map ModuleGlobal.Action.core⟩ p

def resolve (ctx : Context) (root : Modules.File) (ts : Tokens) : List Modules.File → Option Request
  | [] => self ctx root ts
  | [child] => do
    guard (root.name != child.name)
    let p ← script ctx.goal ts
    let u ← ModuleGlobal.Read.unit child
    validate ctx u p
  | _ => none

-- All admitted bindings obey strict restrictions. After tokenization,
-- the only remaining caller distinction is the Script declaration pair.
def grammar (ctx : Context) : Context :=
  ⟨if ctx.goal.annexB then .script false else .module,ctx.helper⟩

def graph (ctx : Context) : List Modules.File → Option Request
  | [] => none
  | root :: rest => do
    guard (decide (Modules.fileFormat root.name = some .javascript))
    let ts ← ctx.goal.lex root.source
    resolve (grammar ctx) root ts rest

end Read

def Reads (ctx : Context) (files : List Modules.File) (r : Request) : Prop :=
  ∃ root rest ts, files = root :: rest ∧ Modules.fileFormat root.name = some .javascript ∧
    Runtime.Lex.Scanned ctx.goal.annexB true (bytes root.source) ts ∧
    Read.resolve (Read.grammar ctx) root ts rest = some r

theorem parsed {ctx files r} (h : Read.graph ctx files = some r) : Reads ctx files r := by
  cases files with
  | nil => contradiction
  | cons root rest =>
    rw [Read.graph] at h
    obtain ⟨_,good,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨ts,scan,seen⟩ := Assign.bind_some_iff.mp h
    exact ⟨root,rest,ts,rfl,of_decide_eq_true (allowed good),ModuleDynamic.Goal.scanned scan,seen⟩

theorem validated {ctx target p r} (h : Read.validate ctx target p = some r) :
    r.program.chain.path = r.target.name ∧ r.program.frame.entersOnce = true ∧
    Read.required r = ctx.helper := by
  unfold Read.validate at h
  obtain ⟨_,path,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,good,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
  cases h
  obtain ⟨once,recorded⟩ := Bool.and_eq_true_iff.mp (allowed good)
  exact ⟨of_decide_eq_true (allowed path),once,eq_of_beq recorded⟩

end JsProof.Test262.ModuleThen
