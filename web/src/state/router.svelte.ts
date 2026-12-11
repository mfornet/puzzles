/** Hash routes: `#/`, `#/p/<id>/design`, `#/p/<id>/solve`, and share links `#s=<payload>`. */
export type Route =
  | { page: 'home' }
  | { page: 'entry'; id: string; mode: 'design' | 'solve' }
  | { page: 'share'; payload: string };

function parse(hash: string): Route {
  const h = hash.replace(/^#/, '');
  if (h.startsWith('s=')) return { page: 'share', payload: h.slice(2) };
  const m = h.match(/^\/p\/([\w-]+)\/(design|solve)$/);
  if (m) return { page: 'entry', id: m[1], mode: m[2] as 'design' | 'solve' };
  return { page: 'home' };
}

class Router {
  route = $state<Route>(parse(location.hash));
  constructor() {
    const sync = () => (this.route = parse(location.hash));
    addEventListener('hashchange', sync);
    addEventListener('popstate', sync);
  }
  go(hash: string, replace = false) {
    if (replace) history.replaceState(null, '', hash);
    else history.pushState(null, '', hash);
    this.route = parse(hash);
  }
}

export const router = new Router();
export const entryHash = (id: string, mode: 'design' | 'solve') => `#/p/${id}/${mode}`;
