import { perShare } from "./src/share.mjs";

function split(x) {
  return perShare(x);
}

export { split as ratio, split as default };
