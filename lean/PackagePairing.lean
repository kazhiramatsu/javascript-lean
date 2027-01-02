import PackageClient
import PackageRenameSyntax
import PackagePruneReach

/-! Discover a candidate renaming from an emitted file. This search is not
    a certificate. The independent comparison must still check both programs,
    every translated body and the public boundary. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Package.Pairing
open PackageRename (Table sameBody)

-- Static call sites in execution order within each expression, including
-- both conditional arms and every argument before its enclosing call.
mutual
  private def calls : Expr → List String → List String
    | .lit _, acc | .var _ _, acc => acc
    | .neg a, acc => calls a acc
    | .bin _ a b, acc | .bind _ _ a b, acc => calls a (calls b acc)
    | .cond test yes no, acc => calls test (calls yes (calls no acc))
    | .call name _ args, acc => arguments args (name :: acc)

  private def arguments : List Expr → List String → List String
    | [], acc => acc
    | a :: rest, acc => calls a (arguments rest acc)
end

private structure Node where
  decl : Decl
  spelling : String
  sites : List String
  incoming : Nat

-- Package paths and source identifiers never contain a colon. Only the
-- optional tie-breaker ignores the module part of a fully qualified name.
private def spelling (name : String) : String :=
  match (bytes name).dropWhile (· != ':') with
  | ':' :: ':' :: cs => String.ofList cs
  | _ => name

private def index (ds : List Decl) : List Node :=
  let rows := ds.map fun d => (d, calls d.body [])
  let sites := rows.flatMap Prod.snd
  rows.map fun (d,edges) => ⟨d,spelling d.name,edges,sites.count d.name⟩

private def emitted (file : String) (ds : List Decl) : Result (List Decl) := do
  let names := ds.map fun d => (d.name, Linked.qualify file d.name)
  ds.mapM fun d => do
    let body ← Linked.bindCalls names 256 d.body
    return {d with name := Linked.qualify file d.name, body}

private def entries (source : Image) (path file : String) (exports : Table) :
    Result Table := do
  let selected := source.api.filter (·.subpath == path)
  if selected.isEmpty then reject "unknown-subpath" path
  selected.mapM fun api => do
    let some name := exports.lookup api.name | reject "missing-export" api.name
    return (api.target, Linked.qualify file name)

-- For a disconnected component try an uncalled function first. The
-- provisional call-site pairs compare shape even if all names changed.
-- The reverse check also detects two distinct callees mapped to one.
private def guess (left right : List Node) (known : Table) (partialOutput := false) :
    Result (String × String) := do
  let some a := (left.find? (·.incoming == 0)).orElse (fun _ => left.head?) |
    reject "unpaired-output" "no remaining source function"
  let candidates := right.filter fun b =>
    (partialOutput || a.incoming == b.incoming) && a.sites.length == b.sites.length &&
      decide (a.decl.params.length = b.decl.params.length)
  let exact := candidates.filter fun b =>
    let rows := known ++ a.sites.zip b.sites
    sameBody rows a.decl.params b.decl.params a.decl.body b.decl.body &&
      sameBody (rows.map Prod.swap) b.decl.params a.decl.params b.decl.body a.decl.body
  let choices := if exact.isEmpty then candidates else exact
  let some b := (choices.find? (·.spelling == a.spelling)).orElse (fun _ => choices.head?) |
    reject (if partialOutput then "unmatched-output" else "unpaired-function") a.decl.name
  return (a.decl.name,b.decl.name)

-- Both residual inventories shrink together. An already seen source may
-- occur again (e.g. a second public alias), but must have the same target.
-- Only the first visit enqueues the function's static call sites.
private def walk : Nat → List Node → List Node → Table → Table → Result Table
  | _, _, [], [], known => .ok known.reverse
  | 0, _, _, _, _ => reject "pairing-limit" "call-site budget exhausted"
  | n+1, left, right, pending, known => do
    let ((x,y),rest) ← match pending with
      | row :: more => pure (row,more)
      | [] => do
        -- Some disconnected helpers may be absent. In that case use
        -- an output function as the anchor, since every one must match.
        if left.length > right.length then
          let row ← guess right left (known.map Prod.swap) true
          pure (row.swap,[])
        else pure (← guess left right known,[])
    if let some prior := known.lookup x then
      if prior != y then reject "inconsistent-pairing" x
      return ← walk n left right rest known
    let some a := left.find? (·.decl.name == x) | reject "unpaired-function" x
    let some b := right.find? (·.decl.name == y) | reject "unpaired-output" y
    if a.sites.length != b.sites.length then reject "call-site-mismatch" x
    walk n (left.filter (·.decl.name != x)) (right.filter (·.decl.name != y))
      (a.sites.zip b.sites ++ rest) ((x,y) :: known)

/-- Anchor the selected route by public name, then follow paired call
    sites without backtracking. Each step consumes an export, a previously
    unpaired component root or one syntactic call site. -/
def infer (source : Image) (subpath file output : String) : Result Table := do
  if !Linked.Reader.fileName file then reject "invalid-module" file
  let (ds,names) ← Emitted.declarations 0 (bytes output)
  let roots ← entries source subpath file names
  let original := source.graph.program
  if original.length < ds.length then reject "function-count" "additional output declarations"
  -- The minimal selection avoids counting references from dropped
  -- functions. Larger outputs may still include unreachable helpers.
  -- PackagePrune.compare checks the actual table independently.
  let p := if original.length == ds.length then original else
    let needed := PackagePrune.reachable source subpath
    if needed.length == ds.length then PackagePrune.program original needed else original
  let left := index (p.map Function.toDecl)
  let right := index (← emitted file ds)
  let budget := left.foldl (fun n d => n + d.sites.length) (roots.length + left.length)
  walk budget left right roots []

end JsProof.Package.Pairing
