import type { GameId } from '../core/types';

export type Mode = 'auto' | 'button' | 'hidden';

export interface StrategyInfo {
  id: string;
  name: string;
  about: string;
  defaultMode: Mode;
}

/** Frontend strategies that build the tree. They never affect what Lean checks. */
export const STRATEGIES: StrategyInfo[] = [
  {
    id: 'auto-close',
    name: 'close contradictions',
    about: 'Close an open leaf with the trivial rule it breaks.',
    defaultMode: 'auto',
  },
  {
    id: 'auto-finish',
    name: 'finish solved leaves',
    about: 'Record a solved leaf once every item is marked and the grid is valid.',
    defaultMode: 'auto',
  },
  {
    id: 'forced-moves',
    name: 'forced moves',
    about: 'Depth-1 lookahead until nothing changes: each step splits on an item whose other value breaks a rule at once.',
    defaultMode: 'button',
  },
];

const KEY = 'lp:settings:v1';

interface Stored {
  modes: Partial<Record<GameId, Record<string, Mode>>>;
  panels: Record<string, boolean>;
  theme: 'dark' | 'light';
}

function load(): Stored {
  try {
    const s = JSON.parse(localStorage.getItem(KEY) ?? '');
    if (s && typeof s === 'object') return { modes: s.modes ?? {}, panels: s.panels ?? {}, theme: s.theme === 'light' ? 'light' : 'dark' };
  } catch {
    /* fresh */
  }
  return { modes: {}, panels: {}, theme: 'dark' };
}

class Settings {
  state = $state<Stored>(load());

  private save() {
    localStorage.setItem(KEY, JSON.stringify(this.state));
  }

  mode(game: GameId, id: string): Mode {
    return this.state.modes[game]?.[id] ?? STRATEGIES.find((s) => s.id === id)!.defaultMode;
  }

  setMode(game: GameId, id: string, m: Mode) {
    this.state.modes[game] = { ...(this.state.modes[game] ?? {}), [id]: m };
    this.save();
  }

  panelOpen(id: string, dflt = true): boolean {
    return this.state.panels[id] ?? dflt;
  }

  togglePanel(id: string, dflt = true) {
    this.state.panels[id] = !this.panelOpen(id, dflt);
    this.save();
  }

  toggleTheme() {
    this.state.theme = this.state.theme === 'dark' ? 'light' : 'dark';
    this.save();
  }
}

export const settings = new Settings();
