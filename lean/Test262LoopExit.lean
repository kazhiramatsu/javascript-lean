import Test262BindingCorrect

/-!
An ordinary call returns from the first iteration of for or for-of.
The inner binding iterator and the iterator of the outer loop have
different lifetimes. A second next probes the actual generator heap.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.LoopExit

open Read

structure Script where
  loop : Program
  source : String
  expectedDone : Bool
  deriving Repr, Lean.ToExpr

def bare : Instruction → Bool
  | .pause => true
  | _ => false

def simple : Pattern → Bool
  | .bind _ | .hole | .rest (.bind _) => true
  | _ => false

def parse (ts : Tokens) : Option Script := do
  let (iter,ts) ← variableId (← take [.word "const"] ts)
  let ts ← take [.eq,.lp,.word "function",.star] ts
  let (fn,ts) ← fnBody true ts
  guard (fn.code.all bare)
  let ts ← take [.rp,.lp,.rp,.semi,.word "function"] ts
  let (f,ts) ← variableId ts
  guard (iter != f)
  let ts ← take [.lp,.rp,.lc,.word "for",.lp] ts
  let (lexical,ts) ← declarationKind ts
  let ((.array parts,names),ts) ← pattern ts | none
  guard (parts.all simple && !names.contains iter && !names.contains f)
  let ((site,arg),ts) ← head lexical ts
  match site,arg with
  | .forOf _,.array [.atom (.read x)] | .loop _ none,.atom (.read x) => guard (x = iter)
  | _,_ => none
  let ts ← take [.lc,.word "return",.semi,.rc,.rc,.word f,.lp,.rp,.semi] ts
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word iter,.dot,.word "next",
    .lp,.rp,.dot,.word "done",.comma] ts
  let (expectedDone,ts) ← boolean ts
  let [] ← finishCall ts | none
  let loop : Program := {
    setup := [.declare iter true (.immediate fn)], site, pattern := .array parts, names,
    argument := arg, body := [], resume := false, expected := none, after := [], reserved := [f] }
  return ⟨loop,iter,expectedDone⟩

def returning (p : Program) (v : Value) : Action Unit := do
  bindValue p.pattern v
  log .entered

def runLoop (p : Program) : Action Unit := do
  log .invoked
  scope p
  let input ← expression "" p.argument
  match p.site with
  | .loop _ none => returning p input
  | .forOf _ =>
    let it ← acquire input
    let some (v,outer) ← step true it | unsupported
    -- A successful binding enters a body containing just return.
    -- A failed binding closes under a pending throw instead.
    protect outer (returning p v) (close outer)
  | _ => unsupported

def probe (p : Script) : Action Unit := do
  let .obj i ← readName p.source | unsupported
  let yielded ← resume i
  checked ((!yielded) == p.expectedDone)

def run (p : Script) : Action Unit := do
  commands initial p.loop.setup
  runLoop p.loop
  leaveScope
  probe p

def Script.check (p : Script) :=
  match (run p).run (entryState p.loop) with
  | some (.ok (),_) => true
  | _ => false

theorem completed_next {s i} (h : lookup i s.heap = some (.generator none)) :
    (resume i).run s = some (.ok false,s) := by
  have hit : (cellAt i).run s = some (.ok (.generator none),s) := by
    change (need (lookup i s.heap)).run s = _
    rw [h]
    rfl
  rw [resume,normal_bind hit]
  rfl

theorem close_exhausted (s : State) (i : Nat) :
    (do close (.generator i); resume i : Action Bool).run s =
      some (.ok false,(s.push .close).put i (.generator none)) := by
  rw [normal_bind (generator_close s i)]
  exact completed_next (lookup_here i _ _)

theorem return_closes {outer : Cursor} {p v s t}
    (h : (returning p v).run s = some (.ok (),t)) :
    (protect outer (returning p v) (close outer)).run s = (close outer).run t := by
  simp only [protect,h]

theorem attempted_close {outer : Cursor} {p v s t u err result}
    (h : (returning p v).run s = some (.error err,t))
    (closed : (close outer).run t = some (result,u)) :
    (protect outer (returning p v) (close outer)).run s = some (.error err,u) :=
  protected_throw h closed _

def Completed (p : Script) : Prop :=
  ∃ prepared exited caller final,
    Sequence initial (entryState p.loop) p.loop.setup prepared ∧
    (runLoop p.loop).run prepared = some (.ok (),exited) ∧
    leaveScope.run exited = some (.ok (),caller) ∧ (probe p).run caller = some (.ok (),final)

theorem check_iff {p : Script} : p.check = true ↔ Completed p := by
  constructor
  · intro h
    rw [Script.check] at h
    cases result : (run p).run (entryState p.loop) with
    | none => rw [result] at h; cases h
    | some pair =>
      obtain ⟨exit,t⟩ := pair
      cases exit with
      | error e => rw [result] at h; cases h
      | ok u =>
        cases u
        rw [run,then_normal_iff] at result
        obtain ⟨a,setup,tail⟩ := result
        obtain ⟨b,exited,tail⟩ := then_normal_iff.mp tail
        obtain ⟨c,left,done⟩ := then_normal_iff.mp tail
        exact ⟨a,b,c,t,sequence_iff.mp setup,exited,left,done⟩
  · rintro ⟨a,b,c,t,setup,exited,left,done⟩
    have result : (run p).run (entryState p.loop) = some (.ok (),t) := by
      rw [run,then_normal_iff]
      exact ⟨a,sequence_iff.mpr setup,then_normal_iff.mpr ⟨b,exited,then_normal_iff.mpr ⟨c,left,done⟩⟩⟩
    rw [Script.check,result]

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Destructuring.lexAll strict effective ts ∧ parse ts = some p ∧ Completed p

theorem pass {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lexed : Destructuring.lexAll body = .ok ts) (parsed : parse ts = some p)
    (evaluated : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith Destructuring.lexAll bind comment lexed strict,parsed,check_iff.mp evaluated⟩

end JsProof.Test262.Destructuring.LoopExit
