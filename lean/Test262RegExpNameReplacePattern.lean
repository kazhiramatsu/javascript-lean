import Test262RegExpNameCompile

/-! A linear sequence of UTF-16 code-unit or Unicode patterns. Keep
one register per capture and allow Unicode group identifiers. Reject
duplicate decoded labels in this non-disjunctive grammar. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameReplace
open Objects
open Values (Text)
open Objects.RegExpCore (Pattern)
open RegExpNames (Names)
open RegExpLabel (single flags)
open RegExpNameGrammar (named fresh spelling)

def namedUnit (ns : Names) (s : Text) : Option (Pattern × Names × Text) := do
  let (next,c :: 41 :: rest) ← named ns s | none
  return (.group (ns.length+1) (← single c),next,rest)

theorem numbered (ok : namedUnit ns s = some (p,next,rest)) :
    ∃ raw key c body, s = raw ++ (62 :: c :: 41 :: rest) ∧ 62 ∉ raw ∧
      RegExpIdentifier.Denotes true raw key ∧ next = ns ++ [some key] ∧
      (∀ i, ¬ RegExpReferenceNames.NamesAt key 1 ns i) ∧
      single c = some body ∧ p = .group (ns.length+1) body := by
  unfold namedUnit at ok
  obtain ⟨entry,read,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next =>
    obtain ⟨body,atom,done⟩ := Assign.bind_some_iff.mp more
    cases done
    obtain ⟨label,key,update,unique⟩ := fresh read
    obtain ⟨raw,form,closed,valid⟩ := spelling key
    exact ⟨raw,label,_,body,form,closed,valid,update,unique,atom,rfl⟩
  next => cases more

def unit (ns : Names) : Text → Option (Pattern × Names × Text)
  | [] => none
  | 40 :: 63 :: 60 :: s => namedUnit ns s
  | 40 :: c :: 41 :: rest => do
    return (.group (ns.length+1) (← single c),ns ++ [none],rest)
  | c :: rest => do return (← single c,ns,rest)

def sequence : Nat → Pattern → Names → Text → Option (Pattern × Names)
  | _,p,ns,[] => some (p,ns)
  | n+1,p,ns,s => do
    let (q,more,rest) ← unit ns s
    sequence n (.seq p q) more rest
  | _,_,_,_ => none

def body (s : Text) := do
  let (p,ns,rest) ← unit [] s
  sequence s.length p ns rest

def compile (s f : Text) : Option RegExpNames.Program := do
  guard (flags f)
  let (p,ns) ← body s
  guard (ns.length ≤ RegExpSubstitution.budget)
  return ⟨p,ns,f.contains 103,f.contains 117⟩

theorem faithful (ok : compile s f = some p) :
    flags f = true ∧ body s = some (p.body,p.names) ∧
    p.code.captures = p.names.length ∧ p.names.length ≤ RegExpSubstitution.budget ∧
    p.code.global = f.contains 103 ∧ p.unicode = f.contains 117 := by
  unfold compile at ok
  obtain ⟨_,flag,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,pattern,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,size,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  unfold guard at flag size
  split at flag
  next yes =>
    split at size
    next small => exact ⟨yes,pattern,rfl,small,rfl,rfl⟩
    next => cases size
  next => cases flag

end JsProof.Test262.RegExpNameReplace
