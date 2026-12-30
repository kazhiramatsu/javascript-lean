import ObjectRegExpExecAccept

/-! A plain object lacking a flags property reaches the single exec
branch of RegExp.prototype[@@match]. Converting undefined to a String
does not produce a global flag. The global property of the plain
receiver need not be read, even if it has an own getter. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpExec
open Values (Text)

variable {S : Type} {ops : RegExpMatches.Ops S} {h t u : Heap S} {s fs : Text}
  {i : ObjectId}

def flagText : Text := [117,110,100,101,102,105,110,101,100]

theorem undefined_flags (ops : RegExpMatches.Ops S) (h : Heap S) :
    Strings.Coerced ops.exec.strings h .undef .string ops.exec.strings.codec.asText
      (.normal flagText,h) :=
  .value (Conversion.Exotic.run_iff.mp rfl) rfl

theorem single_exec (arg : Strings.allowed s = true)
    (access : RegExpFlags.Accessed ops.exec.getter ops.flagsGetter ops.exec.fuel h i
      Strings.Protocol.flags (.normal v,u))
    (flags : Strings.Coerced ops.exec.strings u v .string ops.exec.strings.codec.asText
      (.normal fs,u))
    (one : fs.contains 103 = false)
    (done : Executes ops.exec u i s out) :
    RegExpMatches.Executed ops h (.object i) (.primitive (.text s))
      (out.map RegExpUnit.external) := by
  refine .normal (RegExpReset.text arg ops h) (.normal access (.normal flags ?_))
  have yes : (RegExpMatches.request i s fs).global = false := one
  unfold RegExpMatches.Chosen
  dsimp only
  rw [yes,ite_eq_right (by decide)]
  rcases out with ⟨k,t⟩
  cases k with
  | normal => exact .normal done rfl
  | typeError => exact .typeError done
  | throwValue => exact .thrown done

theorem no_flags (arg : Strings.allowed s = true)
    (absent : Search h i Strings.Protocol.flags ops.exec.fuel none)
    (done : Executes ops.exec h i s out) :
    RegExpMatches.Executed ops h (.object i) (.primitive (.text s))
      (out.map RegExpUnit.external) :=
  single_exec arg ⟨none,absent,Read.absent⟩ (undefined_flags ops h) rfl done

end JsProof.Objects.RegExpExec
