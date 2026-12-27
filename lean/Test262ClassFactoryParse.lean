import Test262ClassFactoryBuilder
import Test262ClassFactoryLex

/-!
A complete script has two calls to the builder, followed by a
sequence of assertions and side effects. An expected constructor can be
an intrinsic from the script realm, a statically selected host realm,
or a member reached through an instance's stored realm handle.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

namespace Read

def ref : Fresh.Atom → Bool
  | .ref _ => true
  | _ => false

def simpleCall (q : Fresh.Call) : Bool :=
  ref q.base && q.rebind.all ref && q.key != "realm" && q.post == .none &&
    q.args.all (fun a => match a with
      | .value _ | .ref _ => true
      | _ => false)

def simple : Fresh.Expr → Bool
  | .member a key => ref a && key != "realm"
  | .invoke q => simpleCall q
  | .atom (.value _) => true
  | _ => false

def command (links : Option Remote) (ts : Ts) : Option (Command × Ts) := do
  if let some xs := take [.word "assert",.dot,.word "throws",.lp] ts then
    let (e,tail) ← expected links xs
    let tail ← take [.comma,.word "function",.lp,.rp,.lc] tail
    let (q,tail) ← Fresh.Read.call tail
    guard (simpleCall q)
    return (.throws e q,← Fresh.Read.finish (← eat .rc (← terminate tail)))
  let (c,tail) ← Fresh.Read.command ts
  match c with
  | .action q =>
    guard (simpleCall q)
    return (.action q,tail)
  | .compare true l r =>
    guard (simple l && simple r)
    return (.compare l r,tail)
  | _ => none

def commands (links : Option Remote) (rev : List Command) :
    Nat → Ts → Option (List Command)
  | _, [] => some rev.reverse
  | 0,_ => none
  | n+1, ⟨.semi,_⟩::rest => commands links rev n rest
  | n+1, ts => do
    let (cmd,rest) ← command links ts
    commands links (cmd::rev) n rest

def raw (ts : Tokens) : Option Program := do
  let src ← source ts
  let (a,rest) ← useOf src.links src.builder .first src.rest
  let (b,rest) ← useOf src.links src.builder .second rest
  guard (Fresh.distinct (hostNames src.links ++ src.textName.toList ++
    [src.builder.name,a.name,b.name]))
  guard (src.links.isNone || (a.domain != .main && b.domain != .main))
  let cmds ← commands src.links [] (rest.length+1) rest
  return ⟨src.builder,a,b,cmds⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.raw ts
  if p.valid then some p else none

theorem parsed {ts p} (ok : parse ts = some p) : Read.raw ts = some p ∧ p.valid = true := by
  rw [parse] at ok
  obtain ⟨prog,read,ok⟩ := splitBind ok
  change (if prog.valid then some prog else none) = some p at ok
  split at ok
  · rename_i yes
    cases ok
    exact ⟨read,yes⟩
  · cases ok

theorem uses {ts p} (ok : parse ts = some p) :
    ∃ src tail rest, Read.source ts = some src ∧ p.factory = src.builder ∧
      Read.useOf src.links p.factory .first src.rest = some (p.first,tail) ∧
      Read.useOf src.links p.factory .second tail = some (p.second,rest) ∧
      Read.commands src.links [] (rest.length+1) rest = some p.commands := by
  have read := (parsed ok).1
  rw [Read.raw] at read
  obtain ⟨src,source,read⟩ := splitBind read
  obtain ⟨⟨a,tail⟩,one,read⟩ := splitBind read
  obtain ⟨⟨b,rest⟩,two,read⟩ := splitBind read
  obtain ⟨_,_,read⟩ := splitBind read
  obtain ⟨_,_,read⟩ := splitBind read
  obtain ⟨cmds,cmd,read⟩ := splitBind read
  cases read
  exact ⟨src,tail,rest,source,rfl,one,two,cmd⟩
end JsProof.Test262.Classes.Factory
