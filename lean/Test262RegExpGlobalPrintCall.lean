import Test262RegExpGlobalPrintHost

/-! Public flags are read with the state left by both input
conversions. A direct proof also records the value of the global
property used by the inherited getter. The literal's compiled matcher
continues to use its own internal flags. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobalPrint
open Objects
open Values (Text)
open StringScripts (World)
open RegExpGlobal (Library Inspected inspected obtainFlags text)
open RegExpReplace (prepare Prepared gather Gathered)
open RegExpSubstitution (budget Applied)

def renderer (ops : Library) :=
  RegExpReplace.render ops.exec RegExpReplace.unboxed budget

def later (ops : Library) (i : ObjectId) (h : World) (s : Text) (mode : RegExpReplace.Mode) :
    Option (Objects.Value × World) := do
  let (f,u) ← obtainFlags ops i h
  let (.normal flags,w) ← Strings.toText ops.exec.strings u (text f) | none
  if flags = f then
    let (.normal v,t) ← gather ops (renderer ops) i s mode flags w | none
    return (v,t)
  else none

def Later (ops : Library) (i : ObjectId) (h : World) (s : Text) (mode : RegExpReplace.Mode)
    (v : Objects.Value) (t : World) :=
  ∃ f u w, Inspected ops i h f u ∧
    Strings.Coerced ops.exec.strings u (text f) .string ops.exec.strings.codec.asText
      (.normal f,w) ∧ Gathered ops (renderer ops) i s mode f w (.normal v,t)

theorem witnessed (ok : later ops i h s mode = some (v,t)) : Later ops i h s mode v t := by
  obtain ⟨⟨f,u⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨code,w⟩,coerced,rest⟩ := Assign.bind_some_iff.mp rest
  cases code with
  | typeError | throwValue => cases rest
  | normal flags =>
    dsimp only at rest
    split at rest
    next eq =>
      subst flags
      obtain ⟨⟨result,z⟩,called,done⟩ := Assign.bind_some_iff.mp rest
      cases result with
      | typeError | throwValue => cases done
      | normal =>
        cases done
        exact ⟨f,u,w,inspected found,Strings.coerce_iff.mp coerced,
          RegExpReplace.gather_iff.mp called⟩
    next => cases rest

def invoke (ops : Library) (i : ObjectId) (h : World) (subject repl : Text) :
    Option (Objects.Value × World) := do
  let (.normal s,u) ← Strings.toText ops.exec.strings h (text subject) | none
  let (.normal mode,w) ← prepare ops u (text repl) | none
  later ops i w s mode

def Invoked (ops : Library) (i : ObjectId) (h : World) (subject repl : Text)
    (v : Objects.Value) (t : World) :=
  ∃ s u mode w, Strings.Coerced ops.exec.strings h (text subject) .string
    ops.exec.strings.codec.asText (.normal s,u) ∧ Prepared ops u (text repl) (.normal mode,w) ∧
    Later ops i w s mode v t ∧ Applied ops h (.object i) (text subject) (text repl) (.normal v,t)

theorem invoked (ok : invoke ops i h subject repl = some (v,t)) :
    Invoked ops i h subject repl v t := by
  obtain ⟨⟨code,u⟩,input,rest⟩ := Assign.bind_some_iff.mp ok
  cases code with
  | typeError | throwValue => cases rest
  | normal s =>
    obtain ⟨⟨mode,w⟩,pre,done⟩ := Assign.bind_some_iff.mp rest
    cases mode with
    | typeError | throwValue => cases done
    | normal mode =>
      have a := Strings.coerce_iff.mp input
      have b := RegExpReplace.prepare_iff.mp pre
      have c := witnessed done
      refine ⟨s,u,mode,w,a,b,c,?_⟩
      obtain ⟨_,_,_,seen,flags,ran⟩ := c
      exact Outcome.Follows.normal a (.normal b (.normal seen.read (.normal flags ran)))

end JsProof.Test262.RegExpGlobalPrint
