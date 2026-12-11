<script lang="ts">
  import type { Snippet } from 'svelte';
  import { settings } from '../../state/settings.svelte';

  let {
    id,
    title,
    open: dflt = true,
    actions,
    children,
    grow = false,
  }: { id: string; title: string; open?: boolean; actions?: Snippet; children: Snippet; grow?: boolean } = $props();
  const open = $derived(settings.panelOpen(id, dflt));
</script>

<section class="panel" class:open class:grow={grow && open}>
  <header>
    <button class="ghost toggle" onclick={() => settings.togglePanel(id, dflt)} aria-expanded={open}>
      <span class="caret">{open ? '▾' : '▸'}</span> {title}
    </button>
    {#if open && actions}<div class="actions">{@render actions()}</div>{/if}
  </header>
  {#if open}<div class="body">{@render children()}</div>{/if}
</section>

<style>
  .panel {
    border: 1px solid var(--line);
    background: var(--panel);
    border-radius: 4px;
    display: flex;
    flex-direction: column;
    min-height: 0;
  }
  .panel.grow {
    flex: 1 1 0;
  }
  header {
    display: flex;
    align-items: center;
    gap: 6px;
    padding: 2px 4px;
    border-bottom: 1px solid transparent;
    min-height: 28px;
  }
  .open header {
    border-bottom-color: var(--line);
  }
  .toggle {
    padding: 2px 4px;
    color: var(--dim);
    text-transform: uppercase;
    letter-spacing: 0.08em;
    font-size: 11px;
  }
  .toggle:hover {
    color: var(--text);
  }
  .caret {
    display: inline-block;
    width: 1em;
  }
  .actions {
    margin-left: auto;
    display: flex;
    gap: 4px;
    align-items: center;
  }
  .body {
    padding: 8px 10px;
    min-height: 0;
    overflow: auto;
  }
  .grow .body {
    flex: 1 1 0;
  }
  @media (max-width: 900px) {
    .panel.grow {
      flex: none;
    }
    .grow .body {
      flex: none;
      max-height: 320px;
    }
  }
</style>
