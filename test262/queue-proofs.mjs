// Each name is an additional theorem about the same source as the
// primary verdict. The caller must still check the complete source echo.
import { checkEvidence, queueTheorems } from "./flow-proofs.mjs";
export { queueTheorems };

export function queueCoverage(proofs, diagnostics) {
  const count = () => ({ files: 0, variants: 0 });
  const result = { native: count(), reactions: count(), returnProtocol: count(), diagnostics: count() };
  for (const [rows, diagnostic] of [[proofs,false],[diagnostics,true]]) {
    for (const row of rows) {
      const { profile, modes } = row;
      const extra = queueTheorems(profile,diagnostic);
      if (!extra.length) continue;
      checkEvidence(row, diagnostic);
      for (const key of extra) {
        const group = diagnostic ? result.diagnostics : key === "queue" ? result.native : result[key];
        group.files++;
        group.variants += modes.length;
      }
    }
  }
  return result;
}
