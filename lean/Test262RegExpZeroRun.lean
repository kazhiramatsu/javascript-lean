import Test262RegExpZeroDispatch

/-! Preserve declaration order for an inline callback and a callback
held in a separate binding. Assign exec by ordinary [[Set]], initialize
the pending cell and verify the resulting completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpZero
open Objects
open Values (Text)
open StringScripts (World proto)
open RegExpClosures (write localVar read_back)
open RegExpIterator (functionPrototype)
open RegExpMatchReject (put written)
open RegExpMatch (resolve Resolved resolved)
open RegExpProtocol (Expected inspect Observed)
open StringMatchIterator (builtinExec)
open RegExpExec (execKey)

structure Program where
  source : RegExpSyntax.Literal
  separate : Bool
  plan : Plan
  subject : Text
  expected : Expected
  deriving Lean.ToExpr

def initial := RegExpAttributes.initial.heap

def start (p : Program) : Context × World :=
  let f := proto functionPrototype
  if p.separate then
    let (fn,h) := initial.allocate f
    let (r,t) := RegExpCursor.create p.source h
    (⟨r.id,fn,p.source,p.plan⟩,t)
  else
    let (r,h) := RegExpCursor.create p.source initial
    let (fn,t) := h.allocate f
    (⟨r.id,fn,p.source,p.plan⟩,t)

theorem distinct (p : Program) :
    (start p).1.fn ≠ builtinExec ∧ (start p).1.fn ≠ (start p).1.id ∧
    (start p).2.node (start p).1.fn = some (proto functionPrototype) ∧
    (start p).2.node (start p).1.id = some StringFlags.literal := by
  unfold start
  split <;> exact ⟨(by intro eq;cases eq),(by intro eq;cases eq),rfl,rfl⟩

def prepare (c : Context) (h : World) : Option World := do
  let t ← put h c.id execKey (.object c.fn)
  match c.plan with
  | .direct => return t
  | .once _ s => return write t pending (text s)

def Prepared (c : Context) (h t : World) :=
  ∃ u, Objects.Set StringScripts.getter h c.id execKey (.object c.fn) (.object c.id) 3
    (.normal true,u) ∧
    match c.plan with
    | .direct => t = u
    | .once _ s => t = write u pending (text s) ∧ localVar t pending = some (text s)

theorem prepared (ok : prepare c h = some t) : Prepared c h t := by
  obtain ⟨u,set,done⟩ := Assign.bind_some_iff.mp ok
  refine ⟨u,written set,?_⟩
  cases mode : c.plan with
  | direct => rw [mode] at done;cases done;rfl
  | once => rw [mode] at done;cases done;exact ⟨rfl,read_back ..⟩

def path (c : Context) := RegExpProtocol.Kind.matches.path c.id

def run (p : Program) : Option World := do
  let (c,h) := start p
  let t ← prepare c h
  if resolve t (path c) then
    let out ← Objects.RegExpMatches.run (ops c) t (.object c.id) (text p.subject)
    inspect p.expected out
  else none

def Verified (p : Program) :=
  let (c,h) := start p
  ∃ t out u, Prepared c h t ∧ Resolved t (path c) ∧
    (∀ w s, RegExpExec.call (ops c).exec c.id s (.object c.fn) w = execute c.plan w) ∧
    Objects.RegExpMatches.Executed (ops c) t (.object c.id) (text p.subject) out ∧
    Observed p.expected out u

def check (p : Program) := (run p).isSome

theorem verified (ok : check p = true) : Verified p := by
  have ready := (distinct p).1
  cases eq : run p with
  | none => rw [check,eq] at ok;cases ok
  | some u =>
    unfold run at eq
    unfold Verified
    generalize start p = site at ready eq ⊢
    obtain ⟨c,h⟩ := site
    obtain ⟨t,prep,rest⟩ := Assign.bind_some_iff.mp eq
    split at rest
    next found =>
      obtain ⟨out,called,done⟩ := Assign.bind_some_iff.mp rest
      exact ⟨t,out,u,prepared prep,resolved found,dynamic ready,
        Objects.RegExpMatches.run_iff.mp called,RegExpProtocol.observed done⟩
    next => cases rest

end JsProof.Test262.RegExpZero
