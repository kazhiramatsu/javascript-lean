import Test262RegExpContext
import Test262RegExpInvalidRealm

/-! A literal body and a primitive pattern argument enter the same
non-Unicode Pattern grammar. String literal escapes have already been
decoded by the source reader. Modifier edits change the local matcher
environment independently of the original flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModifier
open Objects
open Values (Text)
open RegExpContext (Literal expression build numbered)
open RegExpContext.Syntax (flags modes)
open RegExpFault (Input ascii exact_input)
open RegExpSyntax (Chars)

def spelling (name : String) : Option Input := do
  let '/' :: xs := bytes name | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/' :: fs := xs.dropWhile (fun c => c != '/') | none
  guard (!body.isEmpty)
  return ⟨body.map Char.toNat,some (fs.map Char.toNat)⟩

def admits (cs fs : Chars) :=
  flags (bytes "giysm") fs && cs.all (fun c => 32 ≤ c.toNat && c.toNat < 127) && cs.length ≤ 512

def compile (x : Input) : Option Literal := do
  let cs ← ascii x.pattern
  let fs ← ascii x.code
  if admits cs fs then
    let (body,n,[]) ← expression cs.length (.basic .empty) 0 cs | none
    build body n fs
  else none

structure Decoded (x : Input) (p : Literal) : Prop where
  exact : ∃ cs fs, cs.map Char.toNat = x.pattern ∧ fs.map Char.toNat = x.code ∧
    admits cs fs = true ∧
    expression cs.length (.basic .empty) 0 cs = some (p.rule.body,p.rule.count,[]) ∧
    p.rule.modes = modes fs ∧ p.rule.global = fs.contains 'g' ∧ p.rule.sticky = fs.contains 'y'
  numbered : p.rule.body.upper ≤ p.rule.count ∧ p.rule.count = p.rule.body.slots.length
  flags : p.flags = x.code

theorem decoded (ok : compile x = some p) : Decoded x p := by
  obtain ⟨cs,body,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨fs,opts,tail⟩ := Assign.bind_some_iff.mp tail
  split at tail
  next valid =>
    obtain ⟨⟨q,n,rest⟩,term,done⟩ := Assign.bind_some_iff.mp tail
    cases rest with
    | cons => cases done
    | nil =>
      change build q n fs = some p at done
      have numbered := numbered done
      unfold build at done
      split at done
      next =>
        cases done
        exact ⟨⟨cs,fs,(exact_input body).1,(exact_input opts).1,valid,term,rfl,rfl,rfl⟩,
          ⟨numbered.1,numbered.2.1⟩,(exact_input opts).1⟩
      next => cases done
  next => cases tail

theorem empty_minus (tail : Chars) :
    RegExpContext.Syntax.edits ('-' :: ':' :: tail) = none := rfl

theorem trailing_minus (tail : Chars) :
    RegExpContext.Syntax.edits ('m' :: '-' :: ':' :: tail) =
      some (modes ['m'],modes [],tail) := rfl

end JsProof.Test262.RegExpModifier
