import Test262RegExpShieldScope
import Test262RegExpCallbackBridge

/-! Each computed member call evaluates its literal and the
well-known key, resolves both operands, and performs @@replace
in that heap. A constant Script function ignores its receiver and
all arguments, including the optional groups object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShield
open Objects
open Values (Text)
open StringScripts (World)
open RegExpMatch (resolve Resolved resolved)
open RegExpSubstitution (applyCall Applied applied_iff)
open RegExpCallback (install Action Library)
open RegExpNameCreate (create Created created)
open RegExpNameReplace (compile path)
open RegExpTemplate (text Frame library)

structure Closure where
  id : ObjectId
  result : Text

def Closure.act (c : Closure) : Action := fun h _ _ => some (.normal (text c.result),h)

theorem callback (x : Frame) (c : Closure) (h : World) (self args) :
    let conv := (install (library x) c.id c.act).exec.strings.conversion
    conv.callable h (.object c.id) = true ∧
    conv.call h (.object c.id) self args = some (.normal (text c.result),h) :=
  RegExpCallback.dispatch _ _ _ _ _ _

structure Request where
  pattern : Text
  flags : Text
  replacement : Option Text
  expected : Text
  deriving Lean.ToExpr

def Request.source (q : Request) : RegExpNameCreate.Source := ⟨true,⟨q.pattern,some q.flags⟩⟩

def operand (name : String) (h : World) (x : Frame) (cb : Option Closure) :
    Option Text → Option (Library × Objects.Value)
  | some template => some (library x,text template)
  | none => do
    let c ← cb
    let v ← read h name
    if v = .object c.id then return (install (library x) c.id c.act,v)
    none

inductive Operand (name : String) (h : World) (x : Frame) :
    Option Closure → Option Text → Library → Objects.Value → Prop
  | template : Operand name h x cb (some s) (library x) (text s)
  | function {c : Closure} : Seen h name (.object c.id) →
      Operand name h x (some c) none (install (library x) c.id c.act) (.object c.id)

theorem operand_ok (ok : operand name h x cb opt = some (lib,v)) :
    Operand name h x cb opt lib v := by
  cases opt with
  | some => cases ok;exact .template
  | none =>
    cases cb with
    | none => cases ok
    | some c =>
      change (read h name).bind (fun y => if y = .object c.id then
        some (install (library x) c.id c.act,y) else none) = _ at ok
      obtain ⟨y,hit,done⟩ := Assign.bind_some_iff.mp ok
      split at done
      next equal => subst y;cases done;exact .function (seen hit)
      next => cases done

def step (ns : Names) (cb : Option Closure) (q : Request) (h : World) : Option World := do
  let (x,t) ← create compile q.source h
  if resolve t (path x.id) then
    let subject ← read t ns.subject
    let (lib,v) ← operand ns.replacer t x cb q.replacement
    let (.normal (.primitive (.text actual)),u) ←
      applyCall lib t (.object x.id) subject v | none
    if actual = q.expected ∧ u.node 1 = h.node 1 then return u
  none

structure Step (ns : Names) (cb : Option Closure) (q : Request) (h u : World) : Prop where
  performed : ∃ x t subject lib v, Created compile q.source h x t ∧
    Resolved t (path x.id) ∧ Seen t ns.subject subject ∧
    Operand ns.replacer t x cb q.replacement lib v ∧
    Applied lib t (.object x.id) subject v (.normal (text q.expected),u)
  unchanged : u.node 1 = h.node 1

theorem stepped (ok : step ns cb q h = some u) : Step ns cb q h u := by
  unfold step at ok
  obtain ⟨⟨x,t⟩,ready,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next found =>
    obtain ⟨subject,hit,after⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨lib,v⟩,arg,rest⟩ := Assign.bind_some_iff.mp after
    obtain ⟨_,ran,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next =>
      split at done
      next eq =>
        cases done
        rw [eq.1] at ran
        exact ⟨⟨x,t,subject,lib,v,created ready,resolved found,seen hit,operand_ok arg,
          applied_iff.mp ran⟩,eq.2⟩
      next => cases done
    next => cases done
  next => cases more

end JsProof.Test262.RegExpShield
