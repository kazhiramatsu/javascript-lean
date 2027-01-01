import FlowSyntax

/-!
Lexical declarations with an early use need a location at block entry.
The scan includes nested functions. A shadowing declaration can cause an
extra reservation, but it cannot hide a use from the scan. Name resolution
continues to choose the innermost binding at the point of execution.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Lexical

mutual
  def mentions (x : String) : Expr → Bool
    | .lit _ | .self | .newTarget | .privateName _ => false
    | .staticBlock body => inBlock x body
    | .fixed w => x == w.base
    | .privateGet base _ | .privateIn _ base => mentions x base
    | .ident y => x == y
    | .arrow _ body _ | .function _ _ body _ | .method _ _ body => inBlock x body
    | .nextBinding y e => x == y || mentions x e
    | .delete e | .typeOf e | .unary _ e | .get e _ | .superGet e | .update _ _ e => mentions x e
    | .binary _ a b | .comma a b | .hasKey a b | .instanceOf a b | .index a b | .assign a b | .modify _ a b =>
      mentions x a || mentions x b
    | .choose e a b => mentions x e || mentions x a || mentions x b
    | .chain e links => mentions x e || inChain x links
    | .call e args | .construct e args => mentions x e || inArgs x args
    | .superCall args => inArgs x args
    | .classDef _ parent ctor members _ =>
      inParent x parent || inConstructor x ctor || inClass x members
    | .proxy _ args => x == "Proxy" || inArgs x args
    | .reflect _ args | .reflectApply args | .reflectConstruct args => x == "Reflect" || inArgs x args
    | .conversionCall op args => x == op.base || inArgs x args
    | .isArrayCall args => x == "Array" || inArgs x args
    | .objectCall _ args => x == "Object" || inArgs x args
    | .array items => inItems x items
    | .record fields => inFields x fields
  termination_by structural e => e

  def inChain (x : String) : List ChainLink → Bool
    | [] => false
    | .index _ e :: rest => mentions x e || inChain x rest
    | .call _ args :: rest => inArgs x args || inChain x rest
    | _ :: rest => inChain x rest
  termination_by structural xs => xs

  def inArgs (x : String) : List Expr → Bool
    | [] => false
    | e :: es => mentions x e || inArgs x es
  termination_by structural es => es

  def inItems (x : String) : List (Option Expr) → Bool
    | [] => false
    | none :: es => inItems x es
    | some e :: es => mentions x e || inItems x es
  termination_by structural es => es

  def inFields (x : String) : List (Option Expr × Expr) → Bool
    | [] => false
    | (none,e) :: fs => mentions x e || inFields x fs
    | (some k,e) :: fs => mentions x k || mentions x e || inFields x fs
  termination_by structural fs => fs

  def inParent (x : String) : Option Expr → Bool
    | none => false
    | some e => mentions x e
  termination_by structural p => p

  def inConstructor (x : String) : Option (List String × List Stmt) → Bool
    | none => false
    | some (_,body) => inBlock x body
  termination_by structural c => c

  def inClass (x : String) : List (Bool × Expr × Expr) → Bool
    | [] => false
    | (_,k,e) :: es => mentions x k || mentions x e || inClass x es
  termination_by structural es => es

  def inStatement (x : String) : Stmt → Bool
    | .skip | .breakLoop | .nextLoop | .reserve .. => false
    | .expr e | .ret e | .raise e | .declare _ _ e | .initLexical _ e => mentions x e
    | .block body => inBlock x body
    | .branch e a b => mentions x e || inStatement x a || inStatement x b
    | .loop e b => mentions x e || inStatement x b
    | .forLoop e u b => mentions x e || mentions x u || inStatement x b
    | .handle a _ b | .cleanup a b => inStatement x a || inStatement x b
  termination_by structural s => s

  def inBlock (x : String) : List Stmt → Bool
    | [] => false
    | s :: ss => inStatement x s || inBlock x ss
  termination_by structural ss => ss
end

/-- Scan each declaration's initializer and earlier statements. Only the
reservation moves. The initializer runs once at its original position. -/
def split (before : List Stmt) : List Stmt → List Stmt × List Stmt
  | [] => ([],[])
  | s :: rest =>
    let (reserved,body) := split (s :: before) rest
    match s with
    | .declare w x e =>
      if mentions x e || inBlock x before then
        (.reserve w x :: reserved,.initLexical x e :: body)
      else (reserved,s :: body)
    | _ => (reserved,s :: body)

def prepare (body : List Stmt) : List Stmt :=
  let (reserved,rest) := split [] body
  reserved ++ rest

/-- A closure created by a let initializer captures the *initial* cell.
The first test runs after the first per-iteration copy. -/
def header (init loop : Stmt) : List Stmt :=
  match init with
  | .declare true x e =>
    if mentions x e then
      [.reserve true x,.initLexical x e,.expr (.nextBinding x (.lit .undef)),loop]
    else [init,loop]
  | _ => prepare [init,loop]

end JsProof.Flow.Lexical
