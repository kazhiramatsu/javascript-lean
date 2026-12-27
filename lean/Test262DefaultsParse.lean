import Test262DefaultsRead

/-!
The Script reader checks the entire callee path of the invocation and
the optional alias. A class instance method is called on the prototype
itself in this profile. No constructor or receiver coercion is needed.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

namespace Read

def errorName : Reader Expected
  | ⟨.word "ReferenceError",_⟩ :: ts => some (.reference,ts)
  | ⟨.word "Test262Error",_⟩ :: ts => some (.harness,ts)
  | _ => none

def callback (ts : Tokens) : Option (Option Expected × Tokens) := do
  if let some rest := take [.word "assert",.dot,.word "throws",.lp] ts then
    let (err,rest) ← errorName rest
    return (some err,← take [.comma,.word "function",.lp,.rp,.lc] rest)
  return (none,ts)

def invoke (fn : Callee) (ts : Tokens) : Option (Call × Tokens) := do
  let (expected,rest) ← callback ts
  let (args,rest) ← list input (← take fn.path rest)
  let next := take [.dot,.word "next",.lp,.rp] rest
  guard (!next.isSome || fn.site.deferred)
  let rest ← take [.semi] (next.getD rest)
  let tail ← if expected.isSome then do close (← take [.rc] rest) else some rest
  return (⟨args,next.isSome,expected⟩,tail)

def aliasRef (fn : Callee) : Reader (Option String)
  | ⟨.word "var",_⟩ :: ts => do
    let (x,⟨.eq,_⟩ :: rest) ← name ts | none
    return (some x,← take [.semi] (← take fn.path rest))
  | ts => some (none,ts)

def functionRef (fn : Callee) (other : Option String) (x : String) : Bool :=
  other == some x || match fn.site with
    | .method .. => false
    | _ => fn.name == x

def after (fn : Callee) (other : Option String) (ts : Tokens) : Option (Post × Tokens) := do
  let rest ← beginCheck ts
  if let ⟨.word x,_⟩::⟨.dot,_⟩::⟨.word "length",_⟩::⟨.comma,_⟩::⟨.number n,_⟩::tail := rest then
    guard (functionRef fn other x)
    return (.arity n,← close tail)
  let (test,rest) ← assertion rest
  return (.check test,rest)

def posts (fn : Callee) (other : Option String) (rev : List Post) :
    Nat → Tokens → Option (List Post)
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, ts => do
    let (a,rest) ← after fn other ts
    posts fn other (a::rev) n rest

def raw (ts : Tokens) : Option Program := do
  let (globals,rest) ← setup [] (ts.length+1) ts
  let ((fn,assigned),rest) ← callee rest
  let (params,rest) ← list formal rest
  let rest ← match fn.site with
    | .arrow => do
      let ⟨.arrow,false⟩ :: tail := rest | none
      some tail
    | _ => some rest
  let (actions,rest) ← body [] (rest.length+1) (← take [.lc] rest)
  let rest ← match fn.site with
    | .method .. => take [.rc] rest
    | _ => some rest
  let rest ← if assigned then take [.semi] rest else some (semi rest)
  let (call,rest) ← invoke fn rest
  let (other,rest) ← aliasRef fn rest
  let checks ← posts fn other [] (rest.length+1) rest
  return ⟨globals,fn,params,actions,call,other,checks⟩

theorem take_source {ks ts rest} (ok : take ks ts = some rest) :
    ts.map Runtime.Token.lexeme = ks ++ rest.map Runtime.Token.lexeme := by
  induction ks generalizing ts with
  | nil => cases ok; rfl
  | cons k ks ih =>
    cases ts with
    | nil => cases ok
    | cons t ts =>
      rw [take] at ok
      split at ok
      · rename_i same
        rw [List.map_cons,same,ih ok]
        rfl
      · cases ok

end Read

def Program.globalNames (p : Program) : List String :=
  p.callee.name :: p.setup.map Prod.fst ++ p.aliasName.toList

def Program.valid (p : Program) : Bool :=
  Read.unique p.globalNames && Read.unique (p.params.map Formal.name) && !p.post.isEmpty

def parse (ts : Tokens) : Option Program := do
  let p ← Read.raw ts
  if p.valid then some p else none

theorem parsed {ts p} (ok : parse ts = some p) : Read.raw ts = some p ∧ p.valid = true := by
  rw [parse] at ok
  obtain ⟨program,found,ok⟩ := splitBind ok
  change (if program.valid then some program else none) = some p at ok
  split at ok
  · rename_i yes
    cases ok
    exact ⟨found,yes⟩
  · cases ok

theorem Read.present_iff {x xs} : Read.present x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => constructor <;> intro h <;> cases h
  | cons y rest ih =>
    rw [Read.present]
    split
    · rename_i same
      cases same
      exact ⟨fun _ => .head _,fun _ => rfl⟩
    · rename_i diff
      constructor
      · intro found
        exact .tail _ (ih.mp found)
      · intro found
        cases found with
        | head => exact False.elim (diff rfl)
        | tail _ more => exact ih.mpr more

theorem Read.unique_iff {xs} : Read.unique xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih =>
    rw [Read.unique,Bool.and_eq_true,ih,Bool.not_eq_true']
    constructor
    · rintro ⟨absent,rest⟩
      apply List.Pairwise.cons _ rest
      intro y member eq
      cases eq
      exact Bool.false_ne_true (absent.symm.trans (Read.present_iff.mpr member))
    · intro good
      cases good with
      | cons ne rest =>
        refine ⟨?_,rest⟩
        cases eq : Read.present x xs with
        | false => rfl
        | true => exact False.elim (ne _ (Read.present_iff.mp eq) rfl)

theorem Program.distinct {p : Program} (ok : p.valid = true) :
    p.globalNames.Nodup ∧ (p.params.map Formal.name).Nodup ∧ p.post ≠ [] := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Read.unique_iff,Read.unique_iff] at ok
  exact ⟨ok.1.1,ok.1.2,fun h => by rw [h] at ok; cases ok.2⟩
end JsProof.Test262.Defaults
