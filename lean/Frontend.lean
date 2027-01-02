import Source
import Contract

set_option backward.match.sparseCases false

namespace JsProof

abbrev TypeEnv := List (String × Kind)

private def requireBig (k : Kind) : Result Unit :=
  if k == .bigint then .ok () else reject "unsupported-type" "BigInt operands required"

private def sameKind (a b : Kind) : Result Kind :=
  if a == b then .ok a else reject "unsupported-type" "different branch result types"

-- No skipped branch is exempt from the scope, type or effect checks.
-- Only earlier-ranked functions have entries in 'known'.
private def infer (p : Program) (known : TypeEnv) : Nat → TypeEnv → Expr → Result Kind
  | 0, _, _ => reject "parser-limit" "static expression depth"
  | _+1, _, .lit v => .ok v.kind
  | _+1, env, .var name pos => do
    let some k := env.lookup name | reject "unbound-name" name pos
    return k
  | n+1, env, .neg x => do
    requireBig (← infer p known n env x)
    return .bigint
  | n+1, env, .bin op x y => do
    let lhs ← infer p known n env x
    let rhs ← infer p known n env y
    match op with
    | .eq => return .boolean
    | .andOp | .orOp => sameKind lhs rhs
    | _ =>
      requireBig lhs
      requireBig rhs
      return .bigint
  | n+1, env, .cond c a b => do
    let _ ← infer p known n env c
    sameKind (← infer p known n env a) (← infer p known n env b)
  | n+1, env, .bind name pos rhs body => do
    -- Forbid shadowing a declaration, including before initialization.
    if (env.lookup name).isSome || (lookup p name).isSome then
      reject "duplicate-binding" name pos
    let ty ← infer p known n env rhs
    infer p known n ((name,ty) :: env) body
  | n+1, env, .call name pos args => do
    if (env.lookup name).isSome then reject "indirect-call" name pos
    let some target := lookup p name | reject "external-call" name pos
    let kinds ← args.mapM (infer p known n env)
    if target.domain != kinds then reject "call-domain" name pos
    let some out := known.lookup name | reject "pending" name pos
    return out

private def rank (p : Program) : Nat → TypeEnv → List Function → Result Unit
  | _, _, [] => .ok ()
  | 0, _, f :: _ => reject "recursive-call" f.name f.offset
  | n+1, known, todo => do
    let mut next := known
    let mut rest := []
    for f in todo do
      match infer p next 256 (f.params.zip f.domain) f.body with
      | .ok k => next := (f.name, k) :: next
      | .error d => if d.code == "pending" then rest := f :: rest else throw (d.inFunction f.name)
    if next.length == known.length then
      reject "recursive-call" "cyclic call graph" (todo.head?.map (·.offset))
    rank p n next rest.reverse

def checkScope (p : Program) : Result Unit := rank p p.length [] p

def frontend (file src spec : String) : Result Program := do
  let ds ← Source.parseAll src
  let specs ← Contract.parseAll file spec
  let p ← Contract.link ds specs
  checkScope p
  return p

-- Expose the bijection as a proposition, independently of how link found
-- its entries. In particular the two lists need not have the same order.
def SameNames (xs ys : List String) :=
  xs.Nodup ∧ ys.Nodup ∧ ∀ k, k ∈ xs ↔ k ∈ ys

def included (xs ys : List String) := xs.all fun x => ys.any fun y => decide (x = y)

private theorem includes (xs ys : List String) (h : included xs ys = true)
    (k : String) (mem : k ∈ xs) : k ∈ ys := by
  unfold included at h
  have hk : ys.any (fun y => decide (k = y)) = true := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      rcases List.mem_cons.mp mem with eq | more
      · exact eq.symm ▸ h.1
      · exact ih h.2 more
  clear h mem
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : k = y
    · exact List.mem_cons.mpr (.inl eq)
    · apply List.mem_cons_of_mem
      apply ih
      simpa only [List.any_cons, eq, decide_false, Bool.false_or] using hk

theorem checkNames {xs ys : List String} (a : xs.Nodup) (b : ys.Nodup)
    (c : included xs ys = true) (d : included ys xs = true) : SameNames xs ys :=
  ⟨a, b, fun k => ⟨includes _ _ c k, includes _ _ d k⟩⟩

def Bound (file src spec : String) (p : Program) : Prop :=
  ∃ ds es, Source.parseAll src = .ok ds ∧ Contract.parseAll file spec = .ok es ∧
    p.map Function.toDecl = ds ∧ Contract.link ds es = .ok p ∧
    checkScope p = .ok () ∧ p ≠ [] ∧ SameNames (ds.map Decl.name) (es.map Contract.Entry.name)

end JsProof
