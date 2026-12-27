import Test262ClassFactoryRead

/-!
Factory bodies are read as ordinary source, a parenthesized class
expression in an eval Script, or a return statement in a dynamically
created FunctionBody. An intrinsic eval passed as an argument is an
indirect call. No dynamic compilation occurs on the host in the Lean
reader.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

namespace Read

def finishBuilder (ts : Ts) := do terminate (← eat .rc ts)

def literal (ts : Ts) : Option (Builder × Ts) := do
  let (name,tail) ← letName ts
  let tail ← take [.word "function",.lp,.rp,.lc] tail
  if let some xs := eat (.word "const") tail then
    let (classId,rest) ← Fresh.Read.variableName xs
    let (items,rest) ← classBody (← eat .assign rest)
    let rest ← Fresh.Read.instantiate classId (← terminate rest)
    return (⟨name,.literal,true,items⟩,← finishBuilder rest)
  let (items,tail) ← classBody (← returnStart tail)
  return (⟨name,.literal,false,items⟩,← finishBuilder (← terminate tail))

def closeEval (create : Bool) (ts : Ts) : Option Ts :=
  if create then eat .rp ts else some ts

def evaluation (binding name : String) (inside : Ts) (arg : Option String) (ts : Ts) :
    Option (Builder × Ts) := do
  let items ← script inside
  guard (arg != some binding)
  let callee := arg.getD "eval"
  let ts ← returnStart ts
  let create := take [.word "new",.lp] ts
  let tail ← take [.word callee,.lp,.word binding,.rp] (create.getD ts)
  let tail ← closeEval create.isSome tail
  let origin := if arg.isSome then Origin.alias else Origin.direct
  return (⟨name,origin,create.isSome,items⟩,← finishBuilder (← terminate tail))

def ctorSource (name : String) (other : Option String) (ts : Ts) : Option Ts := do
  let ts ← eat (.word "new") ts
  let tail ← match other with
    | none => eat (.word "Function") ts
    | some remote => take [.lp,.word remote,.dot,.word "global",.dot,.word "Function",.rp] ts
  terminate (← take [.lp,.word name,.rp] tail)

def dynamic (binding name : String) (inside ts : Ts) : Option (Builder × Ts) := do
  let items ← functionBody inside
  let (realm,ts) := match allocation ts with
    | some (key,false,rest) => (some key,rest)
    | _ => (none,ts)
  let (fn,tail) ← letName ts
  let tail ← ctorSource binding realm tail
  let locals := [binding,fn] ++ realm.toList
  guard (Fresh.distinct locals)
  if let some xs := returnStart tail then
    guard realm.isNone
    let rest ← terminate (← take [.word fn,.lp,.rp] xs)
    return (⟨name,.dynamic,false,items⟩,← finishBuilder rest)
  let (cls,tail) ← letObject tail
  guard (!locals.contains cls)
  let tail ← terminate (← take [.word fn,.lp,.rp] tail)
  let create := [Kind.word "new",.word cls,.lp,.rp]
  if let some other := realm then
    let (obj,tail) ← letName tail
    guard (!locals.contains obj && obj != cls)
    let tail ← terminate (← take create tail)
    let tail ← terminate (← take [.word obj,.dot,.word "realm",.assign,.word other] tail)
    let tail ← terminate (← eat (.word obj) (← returnStart tail))
    return (⟨name,.foreignFunction,true,items⟩,← finishBuilder tail)
  let tail ← terminate (← take create (← returnStart tail))
  return (⟨name,.dynamic,true,items⟩,← finishBuilder tail)

def template (binding : String) (inside ts : Ts) : Option (Builder × Ts) := do
  let (name,tail) ← letName (← terminate ts)
  let tail ← take [.word "function",.lp] tail
  if let some rest := take [.rp,.lc] tail then
    if (eat (.word "return") rest).isSome then
      return ← evaluation binding name inside none rest
    return ← dynamic binding name inside rest
  let (arg,tail) ← localId tail
  evaluation binding name inside (some arg) (← take [.rp,.lc] tail)

structure Source where
  links : Option Remote
  textName : Option String
  builder : Builder
  rest : Ts
  deriving Repr

def source : Tokens → Option Source
  | .plain ts => do
    let (builder,rest) ← literal ts
    return ⟨none,none,builder,rest⟩
  | .template head _ inside tail => do
    let (links,binding) ← bindings head
    let (builder,rest) ← template binding inside tail
    guard (links.isNone || builder.origin == .alias)
    return ⟨links,some binding,builder,rest⟩

theorem compiled_eval {binding name inside arg ts f rest}
    (ok : evaluation binding name inside arg ts = some (f,rest)) :
    script inside = some f.items ∧ f.origin = (if arg.isSome then .alias else .direct) := by
  rw [evaluation] at ok
  obtain ⟨items,parsed,ok⟩ := splitBind ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  cases ok
  exact ⟨parsed,rfl⟩

end Read
end JsProof.Test262.Classes.Factory
