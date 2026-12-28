import Test262RegExpFlagErrorHook

/-! In the borrowed form all three getters come from an object
literal. The direct form creates a literal and a descriptor bag.
ObjectDefineProperties first collects and then installs the three
properties. Accessor bodies are closures and have not executed yet. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFlagError
open Objects
open Values (Text)
open StringScripts (World proto)
open RegExpFlags (Flag)
open RegExpMatch (resolve Resolved resolved)

inductive Input where
  | borrowed
  | literal (hint : Text) (pat : RegExpSyntax.Literal)
  deriving Lean.ToExpr

def anonymous : Context × World :=
  let i := initial.nodes.length
  let x : Context := ⟨i,i+1,i+2,i+3,none⟩
  let base := proto 0
    [(Strings.Protocol.flags,.accessor (some x.flags) none true true),
     (Flag.global.key,.accessor (some x.global) none true true),
     (Flag.unicode.key,.accessor (some x.unicode) none true true)]
  let t := (initial.allocate base).2
  (x,(((t.allocate fn).2.allocate fn).2.allocate fn).2)

def getterField (h : World) : ObjectId × ObjectId × World :=
  let i := h.nodes.length
  let attr := proto 0 [(PrimitiveHome.key "get",.fresh (.object (i+1)))]
  (i,i+1,((h.allocate attr).2.allocate fn).2)

def bag (c : Hook) (i : ObjectId) (h : World) : Context × ObjectId × World :=
  let (j,u) := h.allocate (proto 0)
  let (a,f,t) := getterField u
  let (b,g,t) := getterField t
  let (d,l,t) := getterField t
  let o := proto 0
    [(Strings.Protocol.flags,.fresh (.object a)),(Flag.global.key,.fresh (.object b)),
     (Flag.unicode.key,.fresh (.object d))]
  (⟨i,f,g,l,some c⟩,j,t.setNode j o)

def setup : Input → Option (Context × World)
  | .borrowed => some anonymous
  | .literal hint pat => do
    let (c,h) := conversion initial hint
    let (rx,t) := RegExpCursor.create pat h
    if resolve initial primitive && resolve t definitions then
      let (x,j,b) := bag c rx.id t
      let (.normal (.object r),u) ← Properties.defineProperties (hooks x) b 3 x.id j | none
      if x.id = r then return (x,u) else none
    else none

inductive Ready : Input → Context → World → Prop where
  | borrowed : anonymous = (x,h) → Ready .borrowed x h
  | literal : Resolved initial primitive → conversion initial hint = (c,h) →
      RegExpCursor.create pat h = (rx,t) → Resolved t definitions →
      bag c rx.id t = (x,j,b) →
      Properties.DefinesMany (hooks x) b 3 x.id j (.normal (.object x.id),u) →
      Ready (.literal hint pat) x u

theorem ready (ok : setup input = some (x,h)) : Ready input x h := by
  cases input with
  | borrowed => exact .borrowed (Option.some.inj ok)
  | literal hint pat =>
    rw [setup] at ok
    dsimp only at ok
    split at ok
    next valid =>
      obtain ⟨prim,method⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨⟨code,u⟩,run,done⟩ := Assign.bind_some_iff.mp ok
      cases code with
      | throwValue | typeError => cases done
      | normal v =>
        cases v with
        | primitive | symbol => cases done
        | object i =>
          dsimp only at done
          split at done
          next eq =>
            subst i
            cases done
            exact .literal (resolved prim) rfl rfl (resolved method) rfl
              (Properties.defineProperties_iff.mp run)
          next => cases done
    next => cases ok

end JsProof.Test262.RegExpFlagError
